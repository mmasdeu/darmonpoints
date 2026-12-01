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

Many values (all the values of a cocycle at the generators, the results of
:meth:`KronHorner.trie_apply`) are passed as an :class:`NmodVec`: a flat
vector of residues modulo a word-size modulus, stored with FLINT, whose
entries are read as consecutive row-major blocks of moments.
"""

from cpython.bytes cimport PyBytes_AS_STRING, PyBytes_FromStringAndSize
from libc.stdlib cimport free, malloc
from libc.string cimport memcpy
from sage.libs.flint.types cimport nmod_t, slong, ulong

from sage.matrix.constructor import Matrix
from sage.rings.integer_ring import ZZ


cdef extern from "flint/nmod_types.h":
    ctypedef struct nmod_mat_struct:
        pass


cdef extern from "flint/nmod_vec.h":
    void nmod_init(nmod_t * mod, ulong n)
    ulong * _nmod_vec_init(slong len)
    void _nmod_vec_clear(ulong * vec)
    void _nmod_vec_zero(ulong * vec, slong len)
    void _nmod_vec_set(ulong * res, const ulong * vec, slong len)
    void _nmod_vec_add(ulong * res, const ulong * vec1, const ulong * vec2, slong len, nmod_t mod)
    void _nmod_vec_sub(ulong * res, const ulong * vec1, const ulong * vec2, slong len, nmod_t mod)
    void _nmod_vec_neg(ulong * res, const ulong * vec, slong len, nmod_t mod)
    void _nmod_vec_scalar_mul_nmod(ulong * res, const ulong * vec, slong len, ulong c, nmod_t mod)
    void _nmod_vec_scalar_addmul_nmod(ulong * res, const ulong * vec, slong len, ulong c, nmod_t mod)


def _check_modulus(modulus):
    m = int(modulus)
    if m < 2 or m >= 2**63:
        raise ValueError("the modulus must be between 2 and 2^63")
    return m


def _nmodvec_from_bytes(modulus, slong length, bytes data):
    r"""
    Unpickle an :class:`NmodVec` (see ``NmodVec.__reduce__``).
    """
    cdef NmodVec ans = NmodVec(modulus, length)
    if len(data) != length * <slong> sizeof(ulong):
        raise ValueError("wrong number of bytes")
    memcpy(ans.v, PyBytes_AS_STRING(data), length * sizeof(ulong))
    return ans


cdef class NmodVec:
    r"""
    A vector of integers modulo ``modulus`` (between 2 and `2^{63}`), stored
    with FLINT (``nmod_vec``). The entries are the residues in
    ``[0, modulus)``, and are read and written as Python integers.

    It holds cochains of moments: the values at the generators of Gamma_S, as
    consecutive D x D blocks (row-major) of moments (one block per value in
    weight two, four consecutive blocks, the components of `1, \epsilon_1,
    \epsilon_2, \epsilon_1 \epsilon_2`, for `\Lambda`-valued cochains). The
    methods that see this structure take the size of the blocks.

    INPUT:

    - ``modulus`` -- the modulus.
    - ``length`` -- the length (the vector is zero), or
    - ``entries`` -- the entries (integers, reduced modulo ``modulus``).

    EXAMPLES::

        sage: from darmonpoints.kronhorner import NmodVec
        sage: v = NmodVec(3^5, entries=[1, -1, 3^5 + 2, 0])
        sage: v
        NmodVec modulo 243 of length 4: [1, 242, 2, 0]
        sage: w = NmodVec(3^5, 4)
        sage: w[3] = 9
        sage: (v + w * 2).list(), (v - v).is_zero(), len(w)
        ([1, 242, 2, 18], True, 4)
        sage: v.change_modulus(9).list()
        [1, 8, 2, 0]
        sage: loads(dumps(v)).list() == v.list()
        True
    """

    cdef ulong * v
    cdef slong length
    cdef nmod_t mod

    def __cinit__(self, modulus, slong length=0, entries=None):
        cdef slong i
        self.v = NULL
        m = _check_modulus(modulus)
        nmod_init(&self.mod, <ulong> m)
        if entries is not None:
            entries = list(entries)
            length = len(entries)
        if length < 0:
            raise ValueError("the length must be non-negative")
        self.length = length
        self.v = _nmod_vec_init(length + 1)
        if self.v == NULL:
            raise MemoryError
        _nmod_vec_zero(self.v, length + 1)
        if entries is not None:
            for i in range(length):
                self.v[i] = <ulong> (int(entries[i]) % m)

    def __dealloc__(self):
        if self.v != NULL:
            _nmod_vec_clear(self.v)

    def __reduce__(self):
        return _nmodvec_from_bytes, (
            int(self.mod.n),
            self.length,
            PyBytes_FromStringAndSize(<char *> self.v, self.length * sizeof(ulong)),
        )

    def __repr__(self):
        entries = [str(x) for x in self.list(0, min(self.length, 20))]
        if self.length > 20:
            entries.append("...")
        body = "[" + ", ".join(entries) + "]"
        return "NmodVec modulo %s of length %s: %s" % (self.modulus(), self.length, body)

    def modulus(self):
        return int(self.mod.n)

    def __len__(self):
        return self.length

    def __getitem__(self, slong i):
        if i < 0 or i >= self.length:
            raise IndexError("index out of range")
        return int(self.v[i])

    def __setitem__(self, slong i, x):
        if i < 0 or i >= self.length:
            raise IndexError("index out of range")
        self.v[i] = <ulong> (int(x) % int(self.mod.n))

    def list(self, slong start=0, stop=None):
        r"""
        The entries ``start, ..., stop - 1`` as a list of Python integers.
        """
        cdef slong i, end = self.length if stop is None else stop
        if start < 0 or end > self.length or start > end:
            raise IndexError("invalid range")
        return [int(self.v[i]) for i in range(start, end)]

    def copy(self):
        cdef NmodVec ans = NmodVec(self.modulus(), self.length)
        _nmod_vec_set(ans.v, self.v, self.length)
        return ans

    def is_zero(self):
        cdef slong i
        for i in range(self.length):
            if self.v[i]:
                return False
        return True

    cdef NmodVec _compatible(self, other):
        if not isinstance(other, NmodVec):
            raise TypeError("an NmodVec is needed")
        cdef NmodVec o = <NmodVec> other
        if o.mod.n != self.mod.n or o.length != self.length:
            raise ValueError("the vectors must have the same modulus and length")
        return o

    def __add__(self, other):
        cdef NmodVec o = self._compatible(other)
        cdef NmodVec ans = NmodVec(self.modulus(), self.length)
        _nmod_vec_add(ans.v, self.v, o.v, self.length, self.mod)
        return ans

    def __sub__(self, other):
        cdef NmodVec o = self._compatible(other)
        cdef NmodVec ans = NmodVec(self.modulus(), self.length)
        _nmod_vec_sub(ans.v, self.v, o.v, self.length, self.mod)
        return ans

    def __neg__(self):
        cdef NmodVec ans = NmodVec(self.modulus(), self.length)
        _nmod_vec_neg(ans.v, self.v, self.length, self.mod)
        return ans

    def __mul__(self, c):
        r"""
        The product by the integer ``c``.
        """
        if isinstance(c, NmodVec):
            return NotImplemented
        cdef NmodVec ans = NmodVec(self.modulus(), self.length)
        _nmod_vec_scalar_mul_nmod(ans.v, self.v, self.length,
                                  <ulong> (int(c) % self.modulus()), self.mod)
        return ans

    def __rmul__(self, c):
        return self * c

    def change_modulus(self, modulus):
        r"""
        The vector of the residues modulo ``modulus`` of the entries (the
        representatives in ``[0, self.modulus())``): the reduction if
        ``modulus`` divides the modulus, and the lift of the representatives
        if it is larger.
        """
        cdef NmodVec ans = NmodVec(modulus, self.length)
        cdef ulong m = ans.mod.n
        cdef slong i
        for i in range(self.length):
            ans.v[i] = self.v[i] % m
        return ans

    def truncate_blocks(self, slong D, slong K):
        r"""
        Set to zero, in place, the entries (r, c) with r >= K or c >= K of
        every D x D block.
        """
        cdef slong b, r, c, base
        if D <= 0 or self.length % (D * D):
            raise ValueError("the length is not a multiple of %s" % (D * D))
        for b in range(self.length // (D * D)):
            base = b * D * D
            for r in range(D):
                for c in range(D):
                    if r >= K or c >= K:
                        self.v[base + r * D + c] = 0

    def set_strided(self, slong start, slong step, values):
        r"""
        Set, in place, the entry ``start + i * step`` to ``values[i]`` (for
        instance the total masses: the entries (0, 0) of the blocks).
        """
        cdef slong i, k
        m = self.modulus()
        for i, x in enumerate(values):
            k = start + i * step
            if k < 0 or k >= self.length:
                raise IndexError("index out of range")
            self.v[k] = <ulong> (int(x) % m)

    def get_strided(self, slong start, slong step, slong count):
        r"""
        The entries ``start + i * step`` for ``i < count``.
        """
        cdef slong i
        if count > 0 and (start < 0 or start + (count - 1) * step >= self.length):
            raise IndexError("index out of range")
        return [int(self.v[start + i * step]) for i in range(count)]

    def add_blocks(self, NmodVec src, rows, slong D, slong K):
        r"""
        Add, in place, the K x K block ``i`` of ``src`` (at ``i K^2``) to the
        top-left K x K part of the D x D block ``rows[i]`` of ``self`` (at
        ``rows[i] D^2``), for all ``i``.

        EXAMPLES::

            sage: from darmonpoints.kronhorner import NmodVec
            sage: v = NmodVec(7, 18)  # two 3 x 3 blocks
            sage: v.add_blocks(NmodVec(7, entries=[1, 2, 3, 4]), [1], 3, 2)
            sage: v.list(9, 18)
            [1, 2, 0, 3, 4, 0, 0, 0, 0]
        """
        cdef slong i, r, R, n = len(rows)
        if src.mod.n != self.mod.n:
            raise ValueError("the vectors must have the same modulus")
        if K > D or src.length != n * K * K:
            raise ValueError("src must have %s blocks of size %s x %s" % (n, K, K))
        for i in range(n):
            R = rows[i]
            if R < 0 or (R + 1) * D * D > self.length:
                raise IndexError("block %s out of range" % R)
            for r in range(K):
                _nmod_vec_add(self.v + R * D * D + r * D, self.v + R * D * D + r * D,
                              src.v + (i * K + r) * K, K, self.mod)

    def component(self, slong ncomp, slong bs, slong c):
        r"""
        The vector of the blocks ``c, c + ncomp, c + 2 ncomp, ...`` of size
        ``bs`` (for instance the component ``c`` of a `\Lambda`-valued
        cochain, ``ncomp = 4``).
        """
        cdef slong g, ng
        if bs <= 0 or self.length % (ncomp * bs) or not 0 <= c < ncomp:
            raise ValueError("invalid blocks")
        ng = self.length // (ncomp * bs)
        cdef NmodVec ans = NmodVec(self.modulus(), ng * bs)
        for g in range(ng):
            _nmod_vec_set(ans.v + g * bs, self.v + (g * ncomp + c) * bs, bs)
        return ans

    def mix_components(self, slong ncomp, slong bs, M):
        r"""
        The vector whose block ``c`` of every group of ``ncomp`` consecutive
        blocks of size ``bs`` is ``sum_k M[c][k]`` times the block ``k`` of
        the group, for an ``ncomp x ncomp`` integer matrix ``M`` (a list of
        rows).

        EXAMPLES::

            sage: from darmonpoints.kronhorner import NmodVec
            sage: v = NmodVec(11, entries=[1, 2, 3, 4, 5, 6])  # 3 blocks of size 2
            sage: v.mix_components(3, 2, [[1, 0, 0], [2, 1, 0], [0, 0, 0]]).list()
            [1, 2, 5, 8, 0, 0]
        """
        cdef slong g, c, k, ng
        cdef ulong x
        if bs <= 0 or self.length % (ncomp * bs):
            raise ValueError("invalid blocks")
        m = self.modulus()
        coef = [[int(M[c][k]) % m for k in range(ncomp)] for c in range(ncomp)]
        ng = self.length // (ncomp * bs)
        cdef NmodVec ans = NmodVec(m, self.length)
        for c in range(ncomp):
            for k in range(ncomp):
                x = <ulong> coef[c][k]
                if x == 0:
                    continue
                for g in range(ng):
                    _nmod_vec_scalar_addmul_nmod(ans.v + (g * ncomp + c) * bs,
                                                 self.v + (g * ncomp + k) * bs, bs, x, self.mod)
        return ans

    def fil_level(self, p, slong D, slong cap):
        r"""
        The filtration level of the cochain: the minimum, over the nonzero
        entries, of the valuation at ``p`` of the entry plus r + c, where
        (r, c) is its position in its D x D block (the moment `x^c y^r`),
        capped at ``cap``.

        EXAMPLES::

            sage: from darmonpoints.kronhorner import NmodVec
            sage: v = NmodVec(3^6, 8)  # two 2 x 2 blocks
            sage: v.fil_level(3, 2, 6)
            6
            sage: v[1], v[7] = 9, 3; v.fil_level(3, 2, 6)
            3
        """
        cdef ulong pp = <ulong> int(p)
        cdef ulong x
        cdef slong i, off, deg, val, best = cap
        if D <= 0 or self.length % (D * D):
            raise ValueError("the length is not a multiple of %s" % (D * D))
        for i in range(self.length):
            x = self.v[i]
            if x == 0:
                continue
            off = i % (D * D)
            deg = off // D + off % D
            val = 0
            while deg + val < best and x % pp == 0:
                x = x // pp
                val += 1
            if deg + val < best:
                best = deg + val
        return best


cdef slong * _c_array(seq, slong n) except NULL:
    r"""
    A malloc'ed copy of the first ``n`` integers of ``seq`` (to be freed).
    """
    cdef slong i
    cdef slong * a = <slong *> malloc((n + 1) * sizeof(slong))
    if a == NULL:
        raise MemoryError
    try:
        for i in range(n):
            a[i] = seq[i]
    except BaseException:
        free(a)
        raise
    return a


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
    cdef nmod_mat_struct * cos   # ncos * nfac matrices (see set_cosets)
    cdef slong ncos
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
        self.cos = NULL
        self.ncos = 0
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
        for i in range(self.ncos * self.nfac):
            nmod_mat_clear(&self.cos[i])
        free(self.cos)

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

    cdef void _load_vec(self, nmod_mat_struct * dest, NmodVec src, slong base, slong D):
        # dest = the top-left K x K part of the D x D block of src at base
        cdef slong r, c
        for r in range(self.K):
            for c in range(self.K):
                nmod_mat_set_entry(dest, r, c, src.v[base + r * D + c] % self.n)

    def set_values_vec(self, NmodVec vals, slong D, slong offset=0):
        r"""
        Store the values of the cocycle from the vector ``vals``: the block
        ``k`` of the value at the generator ``j + 1`` is the top-left K x K
        part of the D x D block (``D >= K``) at ``offset + (j ncomp + k) D^2``.
        The entries are reduced modulo the modulus of ``self``, which should
        divide that of ``vals``. This is the fast version of :meth:`set_values`.

        EXAMPLES::

            sage: from darmonpoints.kronhorner import KronHorner, NmodVec
            sage: H = KronHorner(3^4, 2, 1, False)
            sage: H.set_letter(1, [identity_matrix(ZZ, 2), identity_matrix(ZZ, 2)])
            sage: H.set_values_vec(NmodVec(3^6, entries=[1, 2, 7, 3, 3^4 + 4, 7, 7, 7, 7]), 3)
            sage: H.weight_two((1,))
            [1 2]
            [3 4]
        """
        cdef slong j, k
        if D < self.K:
            raise ValueError("the blocks must be at least %s x %s" % (self.K, self.K))
        if offset < 0 or offset + self.ngens * self.ncomp * D * D > vals.length:
            raise ValueError("the vector is too short")
        for j in range(self.ngens):
            for k in range(self.ncomp):
                self._load_vec(&self.vals[j * self.ncomp + k], vals,
                               offset + (j * self.ncomp + k) * D * D, D)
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

    cdef void _act(self, nmod_mat_struct * nv, nmod_mat_struct * D,
                   nmod_mat_struct * A2, nmod_mat_struct * A1T,
                   nmod_mat_struct * B2, nmod_mat_struct * B1T,
                   bint lam, bint three):
        # nv = g . D, for the blocks D (one, or four if lam)
        cdef nmod_mat_struct * t0 = &self.tmp[8]
        cdef nmod_mat_struct * t0b = &self.tmp[9]
        cdef nmod_mat_struct * u1 = &self.tmp[10]
        cdef nmod_mat_struct * t2 = &self.tmp[11]
        cdef nmod_mat_struct * t12 = &self.tmp[12]
        cdef nmod_mat_struct * X = &self.tmp[13]
        nmod_mat_mul(t0, &D[0], A1T)
        if not lam:
            nmod_mat_mul(&nv[0], A2, t0)
            return
        nmod_mat_mul(t0b, &D[0], B1T)
        nmod_mat_mul(u1, &D[1], A1T)
        nmod_mat_add(u1, u1, t0b)
        nmod_mat_mul(t2, &D[2], A1T)
        nmod_mat_mul(&nv[0], A2, t0)
        nmod_mat_mul(&nv[1], A2, u1)
        nmod_mat_mul(&nv[2], A2, t2)
        nmod_mat_mul(X, B2, t0)
        nmod_mat_add(&nv[2], &nv[2], X)
        if three:
            nmod_mat_zero(&nv[3])
        else:
            nmod_mat_mul(t12, &D[3], A1T)
            nmod_mat_mul(X, &D[2], B1T)
            nmod_mat_add(t12, t12, X)
            nmod_mat_mul(&nv[3], A2, t12)
            nmod_mat_mul(X, B2, u1)
            nmod_mat_add(&nv[3], &nv[3], X)

    cdef void _alloc_cosets(self, slong m) except *:
        cdef slong i
        for i in range(self.ncos * self.nfac):
            nmod_mat_clear(&self.cos[i])
        free(self.cos)
        self.cos = NULL
        self.ncos = 0
        self.cos = <nmod_mat_struct *> malloc((m * self.nfac + 1) * sizeof(nmod_mat_struct))
        if self.cos == NULL:
            raise MemoryError
        for i in range(m * self.nfac):
            nmod_mat_init(&self.cos[i], self.K, self.K, self.n)
        self.ncos = m

    def set_cosets_vec(self, NmodVec cos, slong nf, slong D):
        r"""
        As :meth:`set_cosets`, from the vector ``cos`` of ``m`` groups of
        ``nf >= nfac`` blocks of size D x D (``D >= K``): the first ``nfac``
        blocks of each group are the matrices of an element (their top-left
        K x K parts are taken).
        """
        cdef slong i, k, m
        if nf < self.nfac or D < self.K or cos.length % (nf * D * D):
            raise ValueError("invalid blocks: %s per element of size %s x %s are needed" % (self.nfac, self.K, self.K))
        m = cos.length // (nf * D * D)
        self._alloc_cosets(m)
        for i in range(m):
            for k in range(self.nfac):
                self._load_vec(&self.cos[i * self.nfac + k], cos, (i * nf + k) * D * D, D)

    def set_cosets(self, cosets):
        r"""
        Store the matrices of the elements ``cosets[k]`` (lists as in
        :meth:`set_letter`), by which :meth:`trie_apply` multiplies the
        values at the words. See also :meth:`set_cosets_vec`.
        """
        cdef slong k, m, i
        m = len(cosets)
        self._alloc_cosets(m)
        for i in range(m):
            if len(cosets[i]) < self.nfac:
                raise ValueError("%s matrices are needed" % self.nfac)
            for k in range(self.nfac):
                self._load(&self.cos[i * self.nfac + k], cosets[i][k])

    def _trie(self, letters, parents, outputs, bint lam, bint three,
              out_cosets=None, out_slots=None, slong nslots=0):
        r"""
        Evaluate the cocycle at all the suffixes stored in a trie.

        The trie is given by ``letters[k]`` (a letter) and ``parents[k]`` (the
        index of the node of the suffix that follows that letter, or -1 for
        the empty suffix), with ``parents[k] < k``: node k is the word
        ``letters[k]`` followed by the word of node ``parents[k]``. Its value
        is computed from that of its parent with one step of the Horner loop
        of :meth:`weight_two` (or :meth:`lam`), so suffixes shared by several
        words are evaluated once.

        All of them are sequences of integers. Without ``out_cosets``, return
        the values at the nodes ``outputs`` as an :class:`NmodVec` of
        ``len(outputs) ncomp`` blocks of size K x K (zero for an output -1).
        With them, return the ``nslots ncomp`` blocks whose group ``s`` is the
        sum of ``h_q . v_q`` over the ``q`` with ``out_slots[q] = s``, where
        ``v_q`` is the value at the node ``outputs[q]`` and ``h_q`` the
        element ``out_cosets[q]`` (see :meth:`set_cosets`).
        """
        cdef slong nn = len(letters)
        cdef slong nout = len(outputs)
        cdef slong ncomp = 4 if lam else 1
        cdef slong k, c, r, cc, q, o, h, sl
        cdef int i
        cdef slong par
        cdef bint acc = out_cosets is not None
        cdef nmod_mat_struct * nodes
        cdef nmod_mat_struct * sums = NULL
        cdef nmod_mat_struct * pv
        cdef nmod_mat_struct * nv
        cdef nmod_mat_struct * b
        cdef nmod_mat_struct * A2
        cdef nmod_mat_struct * A1T
        cdef nmod_mat_struct * B2 = NULL
        cdef nmod_mat_struct * B1T = NULL
        cdef nmod_mat_struct * D = &self.tmp[0]    # 4 blocks: the parent value minus b
        cdef nmod_mat_struct * hv = &self.tmp[4]   # 4 blocks: h . v
        cdef slong * L = NULL
        cdef slong * Pa = NULL
        cdef slong * Ou = NULL
        cdef slong * Co = NULL
        cdef slong * Sl = NULL
        cdef NmodVec out
        cdef slong KK = self.K * self.K
        if not self.have_vals:
            raise ValueError("no values stored")
        if lam and not self.lam_ok:
            raise ValueError("this KronHorner does not have the matrices B1, B2")
        if len(parents) != nn:
            raise ValueError("letters and parents must have the same length")
        if acc and (len(out_cosets) != nout or len(out_slots) != nout):
            raise ValueError("out_cosets and out_slots must be as long as outputs")
        nodes = <nmod_mat_struct *> malloc((nn * ncomp + 1) * sizeof(nmod_mat_struct))
        if nodes == NULL:
            raise MemoryError
        for k in range(nn * ncomp):
            nmod_mat_init(&nodes[k], self.K, self.K, self.n)
        if acc:
            sums = <nmod_mat_struct *> malloc((nslots * ncomp + 1) * sizeof(nmod_mat_struct))
            if sums == NULL:
                raise MemoryError
            for k in range(nslots * ncomp):
                nmod_mat_init(&sums[k], self.K, self.K, self.n)
        try:
            L = _c_array(letters, nn)
            Pa = _c_array(parents, nn)
            Ou = _c_array(outputs, nout)
            if acc:
                Co = _c_array(out_cosets, nout)
                Sl = _c_array(out_slots, nout)
            for k in range(nn):
                i = <int> L[k]
                par = Pa[k]
                if par >= k:
                    raise ValueError("the parents must come before their children")
                if i == 0 or abs(i) > self.ngens:
                    raise ValueError("invalid letter %s" % i)
                b = &self.vals[(abs(i) - 1) * self.ncomp]
                nv = &nodes[k * ncomp]
                A2 = self._f(i, 0)
                A1T = self._f(i, 1)
                if lam:
                    B2 = self._f(i, 2)
                    B1T = self._f(i, 3)
                if par < 0:
                    if i > 0:
                        for c in range(ncomp):
                            nmod_mat_set(&nv[c], &b[c])
                        if lam and three:
                            nmod_mat_zero(&nv[3])
                        continue
                    for c in range(ncomp):
                        nmod_mat_neg(&D[c], &b[c])
                else:
                    pv = &nodes[par * ncomp]
                    for c in range(ncomp):
                        if i > 0:
                            nmod_mat_set(&D[c], &pv[c])
                        else:
                            nmod_mat_sub(&D[c], &pv[c], &b[c])
                self._act(nv, D, A2, A1T, B2, B1T, lam, three)
                if i > 0:
                    for c in range(ncomp):
                        nmod_mat_add(&nv[c], &nv[c], &b[c])
                    if lam and three:
                        nmod_mat_zero(&nv[3])
            if acc:
                for q in range(nout):
                    o = Ou[q]
                    if o < 0:
                        continue
                    if o >= nn:
                        raise ValueError("invalid output node %s" % o)
                    h = Co[q]
                    sl = Sl[q]
                    if h < 0 or h >= self.ncos or sl < 0 or sl >= nslots:
                        raise ValueError("invalid coset or slot")
                    pv = &self.cos[h * self.nfac]
                    if lam:
                        self._act(hv, &nodes[o * ncomp], &pv[0], &pv[1], &pv[2], &pv[3], True, three)
                    else:
                        self._act(hv, &nodes[o * ncomp], &pv[0], &pv[1], NULL, NULL, False, False)
                    for c in range(ncomp):
                        nmod_mat_add(&sums[sl * ncomp + c], &sums[sl * ncomp + c], &hv[c])
                nout = nslots
            out = NmodVec(int(self.n), nout * ncomp * KK)
            for q in range(nout):
                if acc:
                    pv = &sums[q * ncomp]
                else:
                    o = Ou[q]
                    if o < 0:
                        continue
                    if o >= nn:
                        raise ValueError("invalid output node %s" % o)
                    pv = &nodes[o * ncomp]
                for c in range(ncomp):
                    for r in range(self.K):
                        for cc in range(self.K):
                            out.v[(q * ncomp + c) * KK + r * self.K + cc] = nmod_mat_get_entry(&pv[c], r, cc)
            return out
        finally:
            free(L)
            free(Pa)
            free(Ou)
            free(Co)
            free(Sl)
            for k in range(nn * ncomp):
                nmod_mat_clear(&nodes[k])
            free(nodes)
            if sums != NULL:
                for k in range(nslots * ncomp):
                    nmod_mat_clear(&sums[k])
                free(sums)

    def trie_weight_two(self, letters, parents, outputs):
        r"""
        The weight-two values at the nodes ``outputs`` of the trie of suffixes
        given by ``letters`` and ``parents`` (see ``_trie``), as an
        :class:`NmodVec` of ``len(outputs)`` blocks of size K x K; an output
        -1 gives zero.

        EXAMPLES::

            sage: from darmonpoints.kronhorner import KronHorner, NmodVec
            sage: H = KronHorner(3^5, 2, 2, False)
            sage: H.set_letter(1, [matrix(ZZ, 2, [1, 3, 0, 2]), matrix(ZZ, 2, [2, 1, 3, 1])])
            sage: H.set_letter(2, [matrix(ZZ, 2, [2, 0, 3, 1]), matrix(ZZ, 2, [1, 6, 0, 1])])
            sage: H.set_letter(-1, [matrix(ZZ, 2, [4, 0, 1, 1]), matrix(ZZ, 2, [1, 0, 3, 1])])
            sage: H.set_values([[matrix(ZZ, 2, [1, 2, 3, 4])], [matrix(ZZ, 2, [5, 0, 1, 7])]])
            sage: # words (2, 1), (1, 1) and (-1, 2, 1) share the suffix (1,)
            sage: words = [(2, 1), (1, 1), (-1, 2, 1)]
            sage: out = H.trie_weight_two([1, 2, 1, -1], [-1, 0, 0, 1], [1, 2, 3])
            sage: block = lambda q: matrix(ZZ, 2, out.list(4 * q, 4 * q + 4))
            sage: all(block(q) == H.weight_two(w) for q, w in enumerate(words))
            True

        With the action of cosets, summed into two slots::

            sage: h = [[matrix(ZZ, 2, [1, 1, 0, 1]), matrix(ZZ, 2, [3, 0, 1, 1])], [matrix(ZZ, 2, [2, 0, 0, 1]), matrix(ZZ, 2, [1, 0, 0, 1])]]
            sage: H.set_cosets(h)
            sage: out = H.trie_apply([1, 2, 1, -1], [-1, 0, 0, 1], [1, 2, 3], [0, 1, 1], [1, 0, 1], 2)
            sage: act = lambda k, v: h[k][0] * v * h[k][1]
            sage: block(0) == act(1, H.weight_two(words[1])) % 3^5
            True
            sage: block(1) == (act(0, H.weight_two(words[0])) + act(1, H.weight_two(words[2]))) % 3^5
            True

        The same, with the matrices of the cosets in an :class:`NmodVec`
        (blocks of size 3 x 3, of which the top-left 2 x 2 parts are used)::

            sage: pad = lambda m: list(m.augment(zero_vector(ZZ, 2)).stack(zero_vector(ZZ, 3)).list())
            sage: H.set_cosets_vec(NmodVec(3^5, entries=sum((pad(m) for hk in h for m in hk), [])), 2, 3)
            sage: H.trie_apply([1, 2, 1, -1], [-1, 0, 0, 1], [1, 2, 3], [0, 1, 1], [1, 0, 1], 2).list() == out.list()
            True
        """
        return self._trie(letters, parents, outputs, False, False)

    def trie_lam(self, letters, parents, outputs, bint three=False):
        r"""
        As :meth:`trie_weight_two` for `\Lambda`-valued cocycles (see
        :meth:`lam`); returns ``4 len(outputs)`` blocks of size K x K (the
        four components of each value).
        """
        return self._trie(letters, parents, outputs, True, three)

    def trie_apply(self, letters, parents, outputs, cosets, slots, slong nslots, bint three=False):
        r"""
        The sums ``sum_q h_q . c(w_q)`` grouped by slot, where ``w_q`` is the
        word of the node ``outputs[q]`` of the trie, ``h_q`` the element
        ``cosets[q]`` (stored with :meth:`set_cosets`) and the slot is
        ``slots[q]``; an :class:`NmodVec` of ``nslots ncomp`` blocks of size
        K x K. For a
        ``lam`` kernel the values are in `\Lambda` (or `\Lambda/(\epsilon_1
        \epsilon_2)` with ``three``). See :meth:`trie_weight_two`.
        """
        return self._trie(letters, parents, outputs, self.lam_ok, three, cosets, slots, nslots)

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

    def lam(self, word, bint three=False):
        r"""
        The value at ``word`` of the cocycle with values in
        `\Lambda`-distributions stored with ``set_values``, as the tuple of
        its four components (K x K matrices).

        With ``three``, the component of `\epsilon_1 \epsilon_2` is not
        computed (it is returned as zero): this is the evaluation over
        `\Lambda/(\epsilon_1\epsilon_2)`, with 8 instead of 12 products of
        matrices per letter.

        EXAMPLES::

            sage: from darmonpoints.kronhorner import KronHorner
            sage: H = KronHorner(3^4, 2, 1, True)
            sage: M = [matrix(ZZ, 2, [1, 3, 0, 2]), matrix(ZZ, 2, [2, 1, 3, 1]), matrix(ZZ, 2, [0, 3, 6, 1]), matrix(ZZ, 2, [1, 0, 3, 3])]
            sage: H.set_letter(1, M)
            sage: H.set_values([[matrix(ZZ, 2, [k, 1, 2, k]) for k in range(4)]])
            sage: full, part = H.lam((1, 1)), H.lam((1, 1), True)
            sage: full[:3] == part[:3] and part[3].is_zero()
            True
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
                if three:
                    nmod_mat_zero(&m[3])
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
            nmod_mat_mul(&nw[0], A2, t0)
            nmod_mat_mul(&nw[1], A2, u1)
            nmod_mat_mul(&nw[2], A2, t2)
            nmod_mat_mul(X, B2, t0)
            nmod_mat_add(&nw[2], &nw[2], X)
            if three:
                nmod_mat_zero(&nw[3])
            else:
                nmod_mat_mul(t12, &m[3], A1T)
                nmod_mat_mul(X, &m[2], B1T)
                nmod_mat_add(t12, t12, X)
                nmod_mat_mul(&nw[3], A2, t12)
                nmod_mat_mul(X, B2, u1)
                nmod_mat_add(&nw[3], &nw[3], X)
            if i > 0:
                for k in range(4):
                    nmod_mat_add(&m[k], &nw[k], &b[k])
                if three:
                    nmod_mat_zero(&m[3])
            else:
                for k in range(4):
                    nmod_mat_set(&m[k], &nw[k])
            first = False
        return tuple(self._to_sage(&m[k]) for k in range(4))
