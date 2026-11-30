# cython: boundscheck=False, wraparound=False
r"""
Evaluation of cocycles at words for actions that are Kronecker products.

The action of an element of `\Sigma_0(p)^2` on two-variable distributions
(see :mod:`darmonpoints.ocbianchi`) sends the K x K block of moments ``m`` to
``A2 * m * A1^T``, where ``A1`` and ``A2`` are the one-variable matrices of
the two components. The action of weight `(2 + \epsilon_1, 2 + \epsilon_2)`
on distributions with coefficients in
`\Lambda = \QQ_p[\epsilon_1, \epsilon_2]/(\epsilon_1^2, \epsilon_2^2)` also
involves the matrices ``B1`` and ``B2`` of `\log j(g_i, x) \cdot (g_i x)^j`:
on the components ``(m0, m1, m2, m12)`` it is block lower triangular,

- ``m0  -> A2 m0 A1^T``,
- ``m1  -> A2 (m1 A1^T + m0 B1^T)``,
- ``m2  -> A2 m2 A1^T + B2 m0 A1^T``,
- ``m12 -> A2 (m12 A1^T + m2 B1^T) + B2 (m1 A1^T + m0 B1^T)``.

The value of a cocycle `c` at a word is computed from the right (Horner):
`c(g w) = c(g) + g c(w)` and `c(g^{-1} w) = g^{-1} (c(w) - c(g))`. The
class :class:`KronHorner` does the whole loop in C, with FLINT's matrices
modulo a word-size modulus (``nmod_mat``): this avoids the cost of creating
a Sage matrix for every product, which dominates for small blocks, and is
much faster than products of multiprecision integers for large ones.

EXAMPLES::

    sage: from darmonpoints.kronhorner import KronHorner
    sage: K, N = 3, 3^5
    sage: A2 = matrix(ZZ, 3, [1, 2, 0, 3, 1, 1, 0, 6, 2])
    sage: A1 = matrix(ZZ, 3, [2, 0, 1, 1, 1, 0, 3, 0, 1])
    sage: H = KronHorner(N, K, 1, False)
    sage: H.set_letter(1, [A2, A1.transpose()])
    sage: Ainv2, Ainv1 = A2.change_ring(Zmod(N))^-1, A1.change_ring(Zmod(N))^-1
    sage: H.set_letter(-1, [Ainv2.change_ring(ZZ), Ainv1.transpose().change_ring(ZZ)])
    sage: v = matrix(ZZ, 3, [5, 1, 0, 2, 2, 7, 1, 0, 3])
    sage: H.set_values([[v]])
    sage: H.weight_two((1, 1)) == (v + A2 * v * A1.transpose()) % N
    True
    sage: H.weight_two((1, -1)).is_zero()  # c(g g^-1) = 0
    True
"""

from libc.stdlib cimport free, malloc
from sage.libs.flint.types cimport slong, ulong

from sage.matrix.constructor import Matrix
from sage.rings.integer_ring import ZZ


cdef extern from "flint/nmod_types.h":
    ctypedef struct nmod_mat_struct:
        pass


cdef extern from "flint/nmod_mat.h":
    void nmod_mat_init(nmod_mat_struct * mat, slong rows, slong cols, ulong n)
    void nmod_mat_clear(nmod_mat_struct * mat)
    void nmod_mat_zero(nmod_mat_struct * mat)
    void nmod_mat_set(nmod_mat_struct * B, const nmod_mat_struct * A)
    void nmod_mat_add(nmod_mat_struct * C, const nmod_mat_struct * A, const nmod_mat_struct * B)
    void nmod_mat_sub(nmod_mat_struct * C, const nmod_mat_struct * A, const nmod_mat_struct * B)
    void nmod_mat_neg(nmod_mat_struct * B, const nmod_mat_struct * A)
    void nmod_mat_mul(nmod_mat_struct * C, const nmod_mat_struct * A, const nmod_mat_struct * B)
    ulong nmod_mat_get_entry(const nmod_mat_struct * mat, slong i, slong j)
    void nmod_mat_set_entry(nmod_mat_struct * mat, slong i, slong j, ulong x)


# Number of temporary matrices used by the Lambda loop
cdef enum:
    NTMP = 16


cdef class KronHorner:
    r"""
    Horner evaluation of cocycles at words, for actions that are Kronecker
    products, modulo ``modulus`` (less than `2^{63}`) on K x K blocks.

    INPUT:

    - ``modulus`` -- the modulus of the moments.
    - ``K`` -- the size of the blocks.
    - ``ngens`` -- the number of generators; letters are ``1, ..., ngens``
      (a generator) and ``-1, ..., -ngens`` (its inverse).
    - ``lam`` -- whether to also store the matrices ``B1``, ``B2`` and
      evaluate cocycles with values in `\Lambda`-distributions (four
      components) with :meth:`lam`.
    """

    cdef ulong n
    cdef slong K, ngens, nfac, ncomp
    cdef bint lam_ok
    cdef nmod_mat_struct * fac   # (2 ngens + 1) * nfac matrices
    cdef char * have_fac
    cdef nmod_mat_struct * vals  # ngens * ncomp matrices
    cdef bint have_vals
    cdef nmod_mat_struct * tmp   # NTMP matrices
    cdef bint initialized

    def __cinit__(self, modulus, slong K, slong ngens, bint lam):
        cdef slong i, nf, nv
        self.initialized = False
        modulus = ZZ(modulus)
        if modulus < 2 or modulus >= ZZ(2) ** 63:
            raise ValueError("the modulus must be between 2 and 2^63")
        self.n = <ulong> int(modulus)
        self.K = K
        self.ngens = ngens
        self.lam_ok = lam
        self.nfac = 4 if lam else 2
        self.ncomp = 4 if lam else 1
        nf = (2 * ngens + 1) * self.nfac
        nv = ngens * self.ncomp
        self.fac = <nmod_mat_struct *> malloc(nf * sizeof(nmod_mat_struct))
        self.have_fac = <char *> malloc(2 * ngens + 1)
        self.vals = <nmod_mat_struct *> malloc(nv * sizeof(nmod_mat_struct))
        self.tmp = <nmod_mat_struct *> malloc(NTMP * sizeof(nmod_mat_struct))
        if not (self.fac and self.have_fac and self.vals and self.tmp):
            raise MemoryError
        for i in range(nf):
            nmod_mat_init(&self.fac[i], K, K, self.n)
        for i in range(2 * ngens + 1):
            self.have_fac[i] = 0
        for i in range(nv):
            nmod_mat_init(&self.vals[i], K, K, self.n)
        for i in range(NTMP):
            nmod_mat_init(&self.tmp[i], K, K, self.n)
        self.have_vals = False
        self.initialized = True

    def __dealloc__(self):
        cdef slong i
        if not self.initialized:
            return
        for i in range((2 * self.ngens + 1) * self.nfac):
            nmod_mat_clear(&self.fac[i])
        for i in range(self.ngens * self.ncomp):
            nmod_mat_clear(&self.vals[i])
        for i in range(NTMP):
            nmod_mat_clear(&self.tmp[i])
        free(self.fac)
        free(self.have_fac)
        free(self.vals)
        free(self.tmp)

    cdef void _load(self, nmod_mat_struct * dest, M) except *:
        cdef slong i, j
        cdef object n = int(self.n)
        if M.nrows() != self.K or M.ncols() != self.K:
            raise ValueError("the matrices must be %s x %s" % (self.K, self.K))
        cdef list entries = [int(x) % n for x in M.list()]
        for i in range(self.K):
            for j in range(self.K):
                nmod_mat_set_entry(dest, i, j, <ulong> entries[i * self.K + j])

    def set_letter(self, int letter, mats):
        r"""
        Store the matrices of the letter ``letter``: ``[A2, A1^T]``, or
        ``[A2, A1^T, B2, B1^T]`` if ``lam``.
        """
        cdef slong k, s
        if letter == 0 or abs(letter) > self.ngens:
            raise ValueError("invalid letter %s" % letter)
        if len(mats) < self.nfac:
            raise ValueError("%s matrices are needed" % self.nfac)
        s = letter + self.ngens
        for k in range(self.nfac):
            self._load(&self.fac[s * self.nfac + k], mats[k])
        self.have_fac[s] = 1

    def has_letter(self, int letter):
        return bool(self.have_fac[letter + self.ngens])

    def set_values(self, values):
        r"""
        Store the values of the cocycle at the generators: ``values[j]`` is
        the list of the ``ncomp`` K x K blocks of the value at the generator
        ``j + 1`` (one block, or the four components for ``lam``).
        """
        cdef slong j, k
        if len(values) != self.ngens:
            raise ValueError("%s values are needed" % self.ngens)
        for j in range(self.ngens):
            for k in range(self.ncomp):
                self._load(&self.vals[j * self.ncomp + k], values[j][k])
        self.have_vals = True

    def set_values_array(self, arr):
        r"""
        Store the values of the cocycle from an array of 64-bit integers of
        shape ``(ngens, ncomp, D, D)`` with ``D >= K`` (non-negative entries;
        the K x K blocks are taken and reduced modulo the modulus). This is
        the fast version of :meth:`set_values`.

        EXAMPLES::

            sage: import numpy as np
            sage: from darmonpoints.kronhorner import KronHorner
            sage: H = KronHorner(3^4, 2, 1, False)
            sage: H.set_letter(1, [identity_matrix(ZZ, 2), identity_matrix(ZZ, 2)])
            sage: H.set_values_array(np.array([[[[1, 2, 7], [3, 4, 7], [7, 7, 7]]]], dtype=np.int64))
            sage: H.weight_two((1,))
            [1 2]
            [3 4]
        """
        cdef const long long[:, :, :, ::1] a = arr
        cdef slong j, k, r, c
        cdef long long n = <long long> self.n
        if a.shape[0] != self.ngens or a.shape[1] != self.ncomp:
            raise ValueError("the array must have shape (%s, %s, D, D)" % (self.ngens, self.ncomp))
        if a.shape[2] < self.K or a.shape[3] < self.K:
            raise ValueError("the blocks must be at least %s x %s" % (self.K, self.K))
        for j in range(self.ngens):
            for k in range(self.ncomp):
                for r in range(self.K):
                    for c in range(self.K):
                        nmod_mat_set_entry(&self.vals[j * self.ncomp + k], r, c,
                                           <ulong> (a[j, k, r, c] % n))
        self.have_vals = True

    cdef object _to_sage(self, nmod_mat_struct * M):
        cdef slong i, j
        return Matrix(ZZ, self.K, self.K,
                      [nmod_mat_get_entry(M, i, j) for i in range(self.K) for j in range(self.K)])

    cdef nmod_mat_struct * _f(self, int letter, int k) except NULL:
        cdef slong s = letter + self.ngens
        if letter == 0 or abs(letter) > self.ngens or not self.have_fac[s]:
            raise ValueError("the letter %s has no matrices" % letter)
        return &self.fac[s * self.nfac + k]

    def weight_two(self, word):
        r"""
        The value at ``word`` (a sequence of letters) of the weight-two
        cocycle with the stored values (``set_values``), as a K x K matrix.
        """
        cdef nmod_mat_struct * ans = &self.tmp[0]
        cdef nmod_mat_struct * t1 = &self.tmp[1]
        cdef nmod_mat_struct * t2 = &self.tmp[2]
        cdef nmod_mat_struct * A2
        cdef nmod_mat_struct * A1T
        cdef nmod_mat_struct * b
        cdef nmod_mat_struct * sw
        cdef bint first = True
        cdef int i
        if not self.have_vals:
            raise ValueError("no values stored")
        word = list(word)
        if not word:
            nmod_mat_zero(ans)
            return self._to_sage(ans)
        for i in reversed(word):
            A2 = self._f(i, 0)
            A1T = self._f(i, 1)
            b = &self.vals[(abs(i) - 1) * self.ncomp]
            if i > 0:
                if first:
                    nmod_mat_set(ans, b)
                else:
                    nmod_mat_mul(t1, ans, A1T)
                    nmod_mat_mul(t2, A2, t1)
                    nmod_mat_add(ans, t2, b)
            else:
                if first:
                    nmod_mat_neg(t2, b)
                else:
                    nmod_mat_sub(t2, ans, b)
                nmod_mat_mul(t1, t2, A1T)
                nmod_mat_mul(ans, A2, t1)
            first = False
        return self._to_sage(ans)

    def lam(self, word):
        r"""
        The value at ``word`` of the cocycle with values in
        `\Lambda`-distributions stored with ``set_values``, as the tuple of
        its four components (K x K matrices).
        """
        cdef nmod_mat_struct * m = &self.tmp[0]     # current value, 4 blocks: tmp[0..3]
        cdef nmod_mat_struct * nw = &self.tmp[4]    # new value, tmp[4..7]
        cdef nmod_mat_struct * t0 = &self.tmp[8]
        cdef nmod_mat_struct * t0b = &self.tmp[9]
        cdef nmod_mat_struct * u1 = &self.tmp[10]
        cdef nmod_mat_struct * t2 = &self.tmp[11]
        cdef nmod_mat_struct * t12 = &self.tmp[12]
        cdef nmod_mat_struct * X = &self.tmp[13]
        cdef nmod_mat_struct * A2
        cdef nmod_mat_struct * A1T
        cdef nmod_mat_struct * B2
        cdef nmod_mat_struct * B1T
        cdef nmod_mat_struct * b
        cdef nmod_mat_struct * sw
        cdef bint first = True
        cdef int i, k
        if not self.lam_ok:
            raise ValueError("this KronHorner does not have the matrices B1, B2")
        if not self.have_vals:
            raise ValueError("no values stored")
        word = list(word)
        if not word:
            for k in range(4):
                nmod_mat_zero(&m[k])
            return tuple(self._to_sage(&m[k]) for k in range(4))
        for i in reversed(word):
            A2 = self._f(i, 0)
            A1T = self._f(i, 1)
            B2 = self._f(i, 2)
            B1T = self._f(i, 3)
            b = &self.vals[(abs(i) - 1) * 4]
            if i > 0 and first:
                for k in range(4):
                    nmod_mat_set(&m[k], &b[k])
                first = False
                continue
            if i < 0:
                for k in range(4):
                    if first:
                        nmod_mat_neg(&m[k], &b[k])
                    else:
                        nmod_mat_sub(&m[k], &m[k], &b[k])
            # The action of the letter on m = (m0, m1, m2, m12), into nw
            nmod_mat_mul(t0, &m[0], A1T)
            nmod_mat_mul(t0b, &m[0], B1T)
            nmod_mat_mul(u1, &m[1], A1T)
            nmod_mat_add(u1, u1, t0b)
            nmod_mat_mul(t2, &m[2], A1T)
            nmod_mat_mul(t12, &m[3], A1T)
            nmod_mat_mul(X, &m[2], B1T)
            nmod_mat_add(t12, t12, X)
            nmod_mat_mul(&nw[0], A2, t0)
            nmod_mat_mul(&nw[1], A2, u1)
            nmod_mat_mul(&nw[2], A2, t2)
            nmod_mat_mul(X, B2, t0)
            nmod_mat_add(&nw[2], &nw[2], X)
            nmod_mat_mul(&nw[3], A2, t12)
            nmod_mat_mul(X, B2, u1)
            nmod_mat_add(&nw[3], &nw[3], X)
            if i > 0:
                for k in range(4):
                    nmod_mat_add(&m[k], &nw[k], &b[k])
            else:
                for k in range(4):
                    nmod_mat_set(&m[k], &nw[k])
            first = False
        return tuple(self._to_sage(&m[k]) for k in range(4))
