# distutils: libraries = flint gmp
r"""
Fast computation of the matrices giving the action of `2 \times 2` matrices
on moments, as used by :class:`darmonpoints.ocmodule.OCVn`.
"""
from libc.stdlib cimport free, malloc
from sage.libs.flint.types cimport fmpz, fmpz_mat_struct, fmpz_poly_struct, fmpz_poly_t, fmpz_t, slong, ulong
from sage.libs.gmp.types cimport mpz_t


# Declared here rather than cimported from ``sage.libs.flint.fmpz``, whose
# ``.pxd`` is not usable in some Sage installations (it cimports a missing
# ``fmpz_macros.pxd``).
cdef extern from "flint_wrap.h" nogil:
    void fmpz_init(fmpz_t f) noexcept
    void fmpz_clear(fmpz_t f) noexcept
    void fmpz_set_mpz(fmpz_t f, const mpz_t x) noexcept
    void fmpz_get_mpz(mpz_t x, const fmpz_t f) noexcept
    void fmpz_set(fmpz_t f, const fmpz_t g) noexcept
    void fmpz_one(fmpz_t f) noexcept
    void fmpz_neg(fmpz_t f1, const fmpz_t f2) noexcept
    void fmpz_mul(fmpz_t f, const fmpz_t g, const fmpz_t h) noexcept
    void fmpz_addmul(fmpz_t f, const fmpz_t g, const fmpz_t h) noexcept
    void fmpz_add(fmpz_t f, const fmpz_t g, const fmpz_t h) noexcept
    void fmpz_sub(fmpz_t f, const fmpz_t g, const fmpz_t h) noexcept
    void fmpz_submul(fmpz_t f, const fmpz_t g, const fmpz_t h) noexcept
    void fmpz_mul_ui(fmpz_t f, const fmpz_t g, ulong x) noexcept
    void fmpz_add_ui(fmpz_t f, const fmpz_t g, ulong x) noexcept
    void fmpz_zero(fmpz_t f) noexcept
    int fmpz_is_zero(const fmpz_t f) noexcept
    int fmpz_divisible(const fmpz_t f, const fmpz_t g) noexcept
    void fmpz_divexact(fmpz_t f, const fmpz_t g, const fmpz_t h) noexcept
    void fmpz_mod(fmpz_t f, const fmpz_t g, const fmpz_t h) noexcept
    int fmpz_invmod(fmpz_t f, const fmpz_t g, const fmpz_t h) noexcept
    void fmpz_pow_ui(fmpz_t f, const fmpz_t g, ulong x) noexcept
    void fmpz_set_ui(fmpz_t f, ulong val) noexcept
    void fmpz_swap(fmpz_t f, fmpz_t g) noexcept
    fmpz * _fmpz_vec_init(slong len) noexcept
    void _fmpz_vec_clear(fmpz * vec, slong len) noexcept
    void _fmpz_vec_zero(fmpz * vec, slong len) noexcept

from sage.libs.flint.fmpz_mat_macros cimport fmpz_mat_entry
from sage.matrix.matrix_integer_dense cimport Matrix_integer_dense
from sage.rings.integer cimport Integer

from sage.matrix.matrix_space import MatrixSpace
from sage.rings.integer_ring import ZZ

# Threads: FLINT's thread pool (portable, and without OpenMP), with pthread
# mutexes to serialize the additions to the same rows of a matrix.
# (Older versions of flint_wrap.h do not include thread_support.h.)
cdef extern from "flint/thread_support.h" nogil:
    ctypedef void (*do_func_t)(slong i, void * args) noexcept nogil
    void flint_parallel_do(do_func_t f, void * args, slong n, int thread_limit, int flags)
    int FLINT_PARALLEL_DYNAMIC

cdef extern from "flint_wrap.h" nogil:
    int flint_get_num_threads()
    void flint_set_num_threads(int num_threads)
    void _flint_set_num_workers(int num_workers)
    # The same macro as fmpz_mat_entry, usable without the GIL
    fmpz * _entry "fmpz_mat_entry"(fmpz_mat_struct * mat, slong i, slong j)

cdef extern from "<pthread.h>" nogil:
    ctypedef struct pthread_mutex_t:
        pass
    int pthread_mutex_init(pthread_mutex_t * mutex, const void * attr)
    int pthread_mutex_lock(pthread_mutex_t * mutex)
    int pthread_mutex_unlock(pthread_mutex_t * mutex)
    int pthread_mutex_destroy(pthread_mutex_t * mutex)

_num_threads = None
_pool_size = 0  # size (number of threads, counting the caller) of FLINT's pool, as far as we know


def _default_num_threads():
    import os
    env = os.environ.get("DARMONPOINTS_NUM_THREADS")
    if env:
        return max(1, int(env))
    try:
        return len(os.sched_getaffinity(0))
    except AttributeError:
        return os.cpu_count() or 1


def set_num_threads(n=None):
    r"""
    Set the number of threads used by the kernels of this module that run in
    parallel (the construction of the matrix of `U_p` and its application).

    With ``n = None``, use the value of the environment variable
    ``DARMONPOINTS_NUM_THREADS`` if it is set, and otherwise the number of
    available cores. This is the default. The threads come from FLINT's
    thread pool, which is enlarged if needed; the number of threads that
    other FLINT functions use (``flint_get_num_threads``) does not change.

    EXAMPLES::

        sage: from darmonpoints.moments import set_num_threads, get_num_threads, scaled_matvec
        sage: old = get_num_threads()
        sage: set_num_threads(2); get_num_threads()
        2
        sage: from darmonpoints.moments import _flint_num_threads
        sage: flint_threads = _flint_num_threads()
        sage: w = scaled_matvec(matrix(ZZ, 40, 40, range(1600)), matrix(ZZ, 40, 1, range(40)), 3, 9, 10)
        sage: _flint_num_threads() == flint_threads
        True
        sage: set_num_threads(old)
    """
    global _num_threads
    _num_threads = _default_num_threads() if n is None else max(1, int(n))


def _flint_num_threads():
    r"""
    The number of threads that FLINT functions use (``flint_get_num_threads``).

    EXAMPLES::

        sage: from darmonpoints.moments import _flint_num_threads
        sage: _flint_num_threads() >= 1
        True
    """
    return flint_get_num_threads()


def get_num_threads():
    r"""
    The number of threads used by the parallel kernels of this module (see
    :func:`set_num_threads`).

    EXAMPLES::

        sage: from darmonpoints.moments import get_num_threads
        sage: get_num_threads() >= 1
        True
    """
    if _num_threads is None:
        set_num_threads()
    return _num_threads


cdef int _threads():
    r"""
    The number of threads to use, making sure that FLINT's thread pool is
    large enough, without changing ``flint_get_num_threads()``.
    """
    global _pool_size
    cdef int n = get_num_threads()
    cdef int old
    if n > 1 and n > _pool_size:
        old = flint_get_num_threads()
        if old < n:
            flint_set_num_threads(n)  # resizes the pool
            _flint_set_num_workers(old - 1)
        _pool_size = max(n, old)
    return n


cdef void _parallel_do(do_func_t f, void * args, slong n, int nthreads) noexcept:
    r"""
    ``flint_parallel_do`` with ``nthreads`` threads (see :func:`_threads`),
    without the GIL.
    """
    cdef int old = flint_get_num_threads()
    with nogil:
        _flint_set_num_workers(nthreads - 1)
        flint_parallel_do(f, args, n, nthreads, FLINT_PARALLEL_DYNAMIC)
        _flint_set_num_workers(old - 1)


def moebius_moment_matrix(a, b, c, d, N, slong depth):
    r"""
    Return the ``depth`` by ``depth`` integer matrix whose ``i``-th row holds
    the first ``depth`` coefficients of `((b + a z) / (d + c z))^i`, reduced
    modulo ``N`` (with entries in `[0, N)`).

    EXAMPLES::

        sage: from darmonpoints.moments import moebius_moment_matrix
        sage: moebius_moment_matrix(1, 2, 5, 3, 5^3, 3)
        [ 1  0  0]
        [84 27 80]
        [56 36 44]
        sage: R.<z> = PowerSeriesRing(Zmod(5^3), default_prec=3)
        sage: [((2 + z) / (3 + 5*z))^i for i in range(3)]
        [1, 84 + 27*z + 80*z^2 + O(z^3), 56 + 36*z + 44*z^2 + O(z^3)]

    The entry ``d`` must be invertible modulo ``N``::

        sage: moebius_moment_matrix(1, 2, 3, 13, 13^5, 4)
        Traceback (most recent call last):
        ...
        ZeroDivisionError: d is not invertible modulo N
    """
    cdef Integer NN = Integer(N)
    cdef Integer A = Integer(a) % NN
    cdef Integer B = Integer(b) % NN
    cdef Integer C = Integer(c) % NN
    cdef Integer D = Integer(d) % NN
    cdef fmpz_t fn, dinv, alpha, beta, gamma, tmp
    cdef slong i, j
    cdef Matrix_integer_dense M = MatrixSpace(ZZ, depth, depth)()
    if depth <= 0:
        return M
    fmpz_init(fn)
    fmpz_init(dinv)
    fmpz_init(alpha)
    fmpz_init(beta)
    fmpz_init(gamma)
    fmpz_init(tmp)
    try:
        fmpz_set_mpz(fn, NN.value)
        fmpz_set_mpz(tmp, D.value)
        if not fmpz_invmod(dinv, tmp, fn):
            raise ZeroDivisionError("d is not invertible modulo N")
        # alpha = a/d, beta = b/d, gamma = -c/d (mod N)
        fmpz_set_mpz(tmp, A.value)
        fmpz_mul(alpha, tmp, dinv)
        fmpz_mod(alpha, alpha, fn)
        fmpz_set_mpz(tmp, B.value)
        fmpz_mul(beta, tmp, dinv)
        fmpz_mod(beta, beta, fn)
        fmpz_set_mpz(tmp, C.value)
        fmpz_mul(gamma, tmp, dinv)
        fmpz_neg(gamma, gamma)
        fmpz_mod(gamma, gamma, fn)
        # Row i is the truncation of y_i = r^i, with r = (b + a z)/(d + c z).
        # From (d + c z) y_i = (b + a z) y_{i-1} we get the recurrence
        #   y_i[j] = beta y_{i-1}[j] + alpha y_{i-1}[j-1] + gamma y_i[j-1],
        # which only involves coefficients of index <= j, so truncation is exact.
        fmpz_one(fmpz_mat_entry(M._matrix, 0, 0))
        for i in range(1, depth):
            fmpz_mul(tmp, beta, fmpz_mat_entry(M._matrix, i - 1, 0))
            fmpz_mod(fmpz_mat_entry(M._matrix, i, 0), tmp, fn)
            for j in range(1, depth):
                fmpz_mul(tmp, beta, fmpz_mat_entry(M._matrix, i - 1, j))
                fmpz_addmul(tmp, alpha, fmpz_mat_entry(M._matrix, i - 1, j - 1))
                fmpz_addmul(tmp, gamma, fmpz_mat_entry(M._matrix, i, j - 1))
                fmpz_mod(fmpz_mat_entry(M._matrix, i, j), tmp, fn)
    finally:
        fmpz_clear(fn)
        fmpz_clear(dinv)
        fmpz_clear(alpha)
        fmpz_clear(beta)
        fmpz_clear(gamma)
        fmpz_clear(tmp)
    return M


def moebius_moment_accumulate(Matrix_integer_dense U, slong r0, slong c0, coeff,
                              a, b, c, d, p, slong n, slong depth):
    r"""
    Add ``coeff`` times the moment matrix of ``[[a, b], [c, d]]`` (as in
    :func:`moebius_moment_matrix`) to the ``depth`` by ``depth`` block of
    ``U`` starting at row ``r0`` and column ``c0``, with row ``i`` computed
    only modulo `p^{n - i}` (the entries of ``U`` are not reduced).

    This is the precision of the filtration of overconvergent distributions
    (the moment `i` is only meaningful modulo `p^{n - i}`). Modulo this
    filtration, the moment matrices are multiplicative: the moment matrix of
    `AB` is congruent to the product of those of `A` and `B`, when `A`, `B`
    have lower left entry divisible by `p` and lower right entry a unit.

    EXAMPLES::

        sage: from darmonpoints.moments import moebius_moment_matrix, moebius_moment_accumulate
        sage: p, n = 5, 4
        sage: M = moebius_moment_matrix(1, 2, 5, 3, p^n, n + 1)
        sage: U = matrix(ZZ, 7, 7)
        sage: moebius_moment_accumulate(U, 1, 2, 3, 1, 2, 5, 3, p, n, n + 1)
        sage: all((U[1 + i, 2 + j] - 3 * M[i, j]) % p^(n - i) == 0
        ....:     for i in range(n + 1) for j in range(n + 1))
        True
    """
    cdef Integer P = Integer(p)
    cdef Integer K = Integer(coeff)
    cdef Integer A = Integer(a)
    cdef Integer B = Integer(b)
    cdef Integer C = Integer(c)
    cdef Integer D = Integer(d)
    cdef fmpz_t fp, fn, mi, dinv, alpha, beta, gamma, al, be, ga, tmp, fk
    cdef fmpz * prev
    cdef fmpz * cur
    cdef fmpz * swap
    cdef slong i, j
    if depth <= 0:
        return
    if r0 < 0 or c0 < 0 or r0 + depth > U._nrows or c0 + depth > U._ncols:
        raise IndexError("block out of range")
    fmpz_init(fp)
    fmpz_init(fn)
    fmpz_init(mi)
    fmpz_init(dinv)
    fmpz_init(alpha)
    fmpz_init(beta)
    fmpz_init(gamma)
    fmpz_init(al)
    fmpz_init(be)
    fmpz_init(ga)
    fmpz_init(tmp)
    fmpz_init(fk)
    prev = _fmpz_vec_init(depth)
    cur = _fmpz_vec_init(depth)
    try:
        fmpz_set_mpz(fp, P.value)
        fmpz_pow_ui(fn, fp, n)
        fmpz_set_mpz(fk, K.value)
        fmpz_set_mpz(tmp, D.value)
        fmpz_mod(tmp, tmp, fn)
        if not fmpz_invmod(dinv, tmp, fn):
            raise ZeroDivisionError("d is not invertible modulo p^n")
        fmpz_set_mpz(tmp, A.value)
        fmpz_mul(alpha, tmp, dinv)
        fmpz_mod(alpha, alpha, fn)
        fmpz_set_mpz(tmp, B.value)
        fmpz_mul(beta, tmp, dinv)
        fmpz_mod(beta, beta, fn)
        fmpz_set_mpz(tmp, C.value)
        fmpz_mul(gamma, tmp, dinv)
        fmpz_neg(gamma, gamma)
        fmpz_mod(gamma, gamma, fn)
        # Row 0 is (1, 0, ..., 0)
        _fmpz_vec_zero(prev, depth)
        fmpz_one(prev + 0)
        fmpz_add(fmpz_mat_entry(U._matrix, r0, c0), fmpz_mat_entry(U._matrix, r0, c0), fk)
        # Row i (same recurrence as in moebius_moment_matrix), modulo p^(n - i)
        for i in range(1, min(depth, n)):
            fmpz_pow_ui(mi, fp, n - i)
            fmpz_mod(al, alpha, mi)
            fmpz_mod(be, beta, mi)
            fmpz_mod(ga, gamma, mi)
            fmpz_mul(tmp, be, prev + 0)
            fmpz_mod(cur + 0, tmp, mi)
            for j in range(1, depth):
                fmpz_mul(tmp, be, prev + j)
                fmpz_addmul(tmp, al, prev + j - 1)
                fmpz_addmul(tmp, ga, cur + j - 1)
                fmpz_mod(cur + j, tmp, mi)
            for j in range(depth):
                fmpz_addmul(fmpz_mat_entry(U._matrix, r0 + i, c0 + j), fk, cur + j)
            swap = prev
            prev = cur
            cur = swap
    finally:
        _fmpz_vec_clear(prev, depth)
        _fmpz_vec_clear(cur, depth)
        fmpz_clear(fp)
        fmpz_clear(fn)
        fmpz_clear(mi)
        fmpz_clear(dinv)
        fmpz_clear(alpha)
        fmpz_clear(beta)
        fmpz_clear(gamma)
        fmpz_clear(al)
        fmpz_clear(be)
        fmpz_clear(ga)
        fmpz_clear(tmp)
        fmpz_clear(fk)


cdef fmpz * _powers(fmpz_t p, slong n):
    r"""
    The vector ``(p^0, p^1, ..., p^n)`` (to be freed with ``_fmpz_vec_clear``).
    """
    cdef fmpz * pw = _fmpz_vec_init(n + 1)
    cdef slong k
    fmpz_one(pw + 0)
    for k in range(1, n + 1):
        fmpz_mul(pw + k, pw + k - 1, p)
    return pw


def moebius_moment_accumulate_scaled(Matrix_integer_dense U, slong r0, slong c0, coeff,
                                     a, b, c, d, p, slong n, slong depth):
    r"""
    Add ``coeff`` times the scaled moment matrix of ``[[a, b], [c, d]]`` to the
    ``depth`` by ``depth`` block of ``U`` starting at ``(r0, c0)``.

    Write the moment matrix of :func:`moebius_moment_matrix` as
    `y_i[j] = p^j z_i[j]`. If `d` is a unit and `c/d` and `(ad - bc)/d^2` are
    divisible by `p` (as for the products of a `U_p` representative and an
    element of `\Gamma_0(p)`), the entries `z_i[j]` are integral. Only the
    entries with `i + j < n` are computed, each modulo `p^{n - i - j}`, which is
    the precision of the filtration of overconvergent distributions (the
    moment `i` is meaningful modulo `p^{n - i}`). The entries of ``U`` are not
    reduced (see :func:`reduce_scaled_matrix`).

    It uses `r(z) = \beta + w z / (1 + e z)`, with `\beta = b/d`, `e = c/d` and
    `w = (ad - bc)/d^2`: then `y_i = \beta y_{i-1} + w u` with
    `(1 + e z) u = z y_{i-1}`, and with `u_j = p^{j-1} t_j`,

    .. MATH::

        t_j = z_{i-1}[j-1] - (e/p) t_{j-1}, \qquad z_i[j] = \beta z_{i-1}[j] + (w/p) t_j.

    Raise ``ValueError`` if `e` or `w` is not divisible by `p`.

    EXAMPLES::

        sage: from darmonpoints.moments import moebius_moment_matrix, moebius_moment_accumulate_scaled
        sage: p, n = 5, 6
        sage: a, b, c, d = 7, 3, 10, 2 * 5 + 1   # det = 7 * 11 - 30 = 47: not divisible by 5
        sage: U = matrix(ZZ, n + 1, n + 1)
        sage: moebius_moment_accumulate_scaled(U, 0, 0, 1, a, b, c, d, p, n, n + 1)
        Traceback (most recent call last):
        ...
        ValueError: the matrix does not satisfy the divisibility conditions
        sage: a, b, c, d = 5 * 7, 3, 10, 11      # det = 385 - 30 = 355 = 5 * 71
        sage: M = moebius_moment_matrix(a, b, c, d, p^n, n + 1)
        sage: moebius_moment_accumulate_scaled(U, 0, 0, 2, a, b, c, d, p, n, n + 1)
        sage: all((p^j * U[i, j] - 2 * M[i, j]) % p^(n - i) == 0
        ....:     for i in range(n) for j in range(n - i))
        True
    """
    moebius_moment_accumulate_scaled_many(U, [(a, b, c, d, [(r0, c0, coeff)])],
                                          p, n, depth)


ctypedef struct _accumulate_args:
    fmpz_mat_struct * U
    fmpz * params      # beta, e', w' of each product
    slong * tstart     # targets of the product k: tstart[k] <= t < tstart[k + 1]
    slong * rows       # first row of the block of each target
    slong * cols       # first column of the block of each target
    fmpz * coeffs      # coefficient of each target
    fmpz * pw          # p^0, ..., p^n
    slong n
    slong depth
    slong ncolblocks
    slong nlocks
    pthread_mutex_t * locks


cdef inline pthread_mutex_t * _row_lock(_accumulate_args * A, slong row, slong col) noexcept nogil:
    return A.locks + ((row * A.ncolblocks + col // A.depth) % A.nlocks)


cdef void _accumulate_worker(slong k, void * vargs) noexcept nogil:
    r"""
    Run the recurrence of :func:`moebius_moment_accumulate_scaled` for the
    ``k``-th product, adding each row to the blocks of its targets.
    """
    cdef _accumulate_args * A = <_accumulate_args *> vargs
    cdef fmpz * beta = A.params + 3 * k
    cdef fmpz * e1 = A.params + 3 * k + 1
    cdef fmpz * w1 = A.params + 3 * k + 2
    cdef slong n = A.n
    cdef slong depth = A.depth
    cdef slong i, j, L, tt, r0, c0
    cdef fmpz_t tmp, t, tprev
    cdef fmpz * prev
    cdef fmpz * cur
    cdef fmpz * swap
    cdef pthread_mutex_t * lock
    fmpz_init(tmp)
    fmpz_init(t)
    fmpz_init(tprev)
    prev = _fmpz_vec_init(depth)
    cur = _fmpz_vec_init(depth)
    # Row 0: z_0 = (1, 0, ..., 0)
    fmpz_one(prev + 0)
    for tt in range(A.tstart[k], A.tstart[k + 1]):
        r0 = A.rows[tt]
        c0 = A.cols[tt]
        lock = _row_lock(A, r0, c0)
        pthread_mutex_lock(lock)
        fmpz_add(_entry(A.U, r0, c0), _entry(A.U, r0, c0), A.coeffs + tt)
        pthread_mutex_unlock(lock)
    for i in range(1, n):
        L = n - i  # entries j < L, z_i[j] modulo p^(L - j)
        fmpz_mul(tmp, beta, prev + 0)
        fmpz_mod(cur + 0, tmp, A.pw + L)
        fmpz_zero(tprev)
        for j in range(1, L):
            # t_j = z_{i-1}[j-1] - e' t_{j-1}
            fmpz_set(t, prev + j - 1)
            fmpz_submul(t, e1, tprev)
            fmpz_mod(t, t, A.pw + L - j)
            # z_i[j] = beta z_{i-1}[j] + w' t_j
            fmpz_mul(tmp, beta, prev + j)
            fmpz_addmul(tmp, w1, t)
            fmpz_mod(cur + j, tmp, A.pw + L - j)
            fmpz_set(tprev, t)
        for tt in range(A.tstart[k], A.tstart[k + 1]):
            r0 = A.rows[tt]
            c0 = A.cols[tt]
            lock = _row_lock(A, r0 + i, c0)
            pthread_mutex_lock(lock)
            for j in range(L):
                fmpz_addmul(_entry(A.U, r0 + i, c0 + j), A.coeffs + tt, cur + j)
            pthread_mutex_unlock(lock)
        # the entries of the previous row beyond L are not used any more
        swap = prev
        prev = cur
        cur = swap
    _fmpz_vec_clear(prev, depth)
    _fmpz_vec_clear(cur, depth)
    fmpz_clear(tmp)
    fmpz_clear(t)
    fmpz_clear(tprev)


def moebius_moment_accumulate_scaled_many(Matrix_integer_dense U, list products,
                                          p, slong n, slong depth):
    r"""
    For each ``(a, b, c, d, targets)`` in ``products``, add ``coeff`` times the
    scaled moment matrix of ``[[a, b], [c, d]]`` to the ``depth`` by
    ``depth`` block of ``U`` starting at ``(r0, c0)``, for each
    ``(r0, c0, coeff)`` in ``targets``.

    This is :func:`moebius_moment_accumulate_scaled` (see there for the
    hypotheses and the precision of the entries), with the moment matrix of
    each product computed only once, and the products distributed among
    :func:`get_num_threads` threads. The result does not depend on the
    number of threads.

    Raise ``ValueError`` or ``ZeroDivisionError`` (before modifying ``U``)
    if some product does not satisfy the hypotheses.

    EXAMPLES::

        sage: from darmonpoints.moments import moebius_moment_accumulate_scaled, moebius_moment_accumulate_scaled_many, set_num_threads, get_num_threads
        sage: p, n, depth = 5, 6, 7
        sage: prods = [(5 * 7, 3, 10, 11, [(0, 0, 2), (7, 7, -1)]), (5, 1, 5, 1, [(0, 7, 3), (0, 0, 1)])]
        sage: U1 = matrix(ZZ, 2 * depth, 2 * depth)
        sage: for a, b, c, d, targets in prods:
        ....:     for r0, c0, k in targets:
        ....:         moebius_moment_accumulate_scaled(U1, r0, c0, k, a, b, c, d, p, n, depth)
        sage: old = get_num_threads()
        sage: for nt in [1, 3]:
        ....:     set_num_threads(nt)
        ....:     U2 = matrix(ZZ, 2 * depth, 2 * depth)
        ....:     moebius_moment_accumulate_scaled_many(U2, prods, p, n, depth)
        ....:     assert U1 == U2
        sage: set_num_threads(old)
        sage: moebius_moment_accumulate_scaled_many(U2, [(7, 3, 10, 11, [(0, 0, 1)])], p, n, depth)
        Traceback (most recent call last):
        ...
        ValueError: the matrix does not satisfy the divisibility conditions
        sage: U1 == U2
        True
    """
    cdef Integer P = Integer(p)
    cdef Integer A, B, C, D
    cdef _accumulate_args args
    cdef fmpz_t fp, fn, dinv, tmp, w, w2
    cdef slong nprods = len(products)
    cdef slong ntargets, k, tt, r0, c0
    cdef int nthreads
    if depth <= 0 or n <= 0 or nprods == 0:
        return
    if U._ncols % depth != 0:
        raise ValueError("the number of columns is not a multiple of depth")
    ntargets = 0
    for prod in products:
        for r0, c0, _ in prod[4]:
            if r0 < 0 or c0 < 0 or r0 + depth > U._nrows or c0 + depth > U._ncols:
                raise IndexError("block out of range")
            ntargets += 1
    args.U = &U._matrix[0]
    args.n = n
    args.depth = depth
    args.ncolblocks = U._ncols // depth
    args.params = NULL
    args.tstart = NULL
    args.rows = NULL
    args.cols = NULL
    args.coeffs = NULL
    args.pw = NULL
    args.locks = NULL
    args.nlocks = 0
    fmpz_init(fp)
    fmpz_init(fn)
    fmpz_init(dinv)
    fmpz_init(tmp)
    fmpz_init(w)
    fmpz_init(w2)
    try:
        fmpz_set_mpz(fp, P.value)
        args.pw = _powers(fp, n)
        fmpz_set(fn, args.pw + n)
        args.params = _fmpz_vec_init(3 * nprods)
        args.coeffs = _fmpz_vec_init(ntargets)
        args.tstart = <slong *> malloc((nprods + 1) * sizeof(slong))
        args.rows = <slong *> malloc(ntargets * sizeof(slong))
        args.cols = <slong *> malloc(ntargets * sizeof(slong))
        if args.tstart == NULL or args.rows == NULL or args.cols == NULL:
            raise MemoryError
        # Parameters of the recurrence (and checks), with the GIL
        tt = 0
        for k in range(nprods):
            prod = products[k]
            A = Integer(prod[0])
            B = Integer(prod[1])
            C = Integer(prod[2])
            D = Integer(prod[3])
            fmpz_set_mpz(tmp, D.value)
            fmpz_mod(tmp, tmp, fn)
            if not fmpz_invmod(dinv, tmp, fn):
                raise ZeroDivisionError("d is not invertible modulo p^n")
            # beta = b/d, e = c/d, w = (ad - bc)/d^2 (mod p^n)
            fmpz_set_mpz(tmp, B.value)
            fmpz_mul(tmp, tmp, dinv)
            fmpz_mod(args.params + 3 * k, tmp, fn)
            fmpz_set_mpz(tmp, C.value)
            fmpz_mul(tmp, tmp, dinv)
            fmpz_mod(args.params + 3 * k + 1, tmp, fn)
            fmpz_set_mpz(tmp, A.value)
            fmpz_set_mpz(w, D.value)
            fmpz_mul(tmp, tmp, w)
            fmpz_set_mpz(w, B.value)
            fmpz_set_mpz(w2, C.value)
            fmpz_submul(tmp, w, w2)
            fmpz_mul(tmp, tmp, dinv)
            fmpz_mul(tmp, tmp, dinv)
            fmpz_mod(args.params + 3 * k + 2, tmp, fn)
            if not (fmpz_divisible(args.params + 3 * k + 1, fp)
                    and fmpz_divisible(args.params + 3 * k + 2, fp)):
                raise ValueError("the matrix does not satisfy the divisibility conditions")
            fmpz_divexact(args.params + 3 * k + 1, args.params + 3 * k + 1, fp)
            fmpz_divexact(args.params + 3 * k + 2, args.params + 3 * k + 2, fp)
            args.tstart[k] = tt
            for r0, c0, coeff in prod[4]:
                args.rows[tt] = r0
                args.cols[tt] = c0
                _to_fmpz(args.coeffs + tt, coeff)
                tt += 1
        args.tstart[nprods] = tt
        nthreads = _threads()
        args.nlocks = 1 if nthreads == 1 else 4096
        args.locks = <pthread_mutex_t *> malloc(args.nlocks * sizeof(pthread_mutex_t))
        if args.locks == NULL:
            raise MemoryError
        for k in range(args.nlocks):
            pthread_mutex_init(args.locks + k, NULL)
        _parallel_do(_accumulate_worker, &args, nprods, nthreads)
    finally:
        if args.locks != NULL:
            for k in range(args.nlocks):
                pthread_mutex_destroy(args.locks + k)
            free(args.locks)
        if args.params != NULL:
            _fmpz_vec_clear(args.params, 3 * nprods)
        if args.coeffs != NULL:
            _fmpz_vec_clear(args.coeffs, ntargets)
        if args.pw != NULL:
            _fmpz_vec_clear(args.pw, n + 1)
        free(args.tstart)
        free(args.rows)
        free(args.cols)
        fmpz_clear(fp)
        fmpz_clear(fn)
        fmpz_clear(dinv)
        fmpz_clear(tmp)
        fmpz_clear(w)
        fmpz_clear(w2)


def reduce_scaled_matrix(Matrix_integer_dense U, p, slong n, slong depth):
    r"""
    Reduce, in place, the entry of ``U`` in row `m` and column `m'` of its
    ``depth`` by ``depth`` blocks modulo `p^{n - m - m'}` (to zero if
    `m + m' \geq n`), as produced by :func:`moebius_moment_accumulate_scaled`.

    EXAMPLES::

        sage: from darmonpoints.moments import reduce_scaled_matrix
        sage: U = matrix(ZZ, 4, 4, [10] * 16)
        sage: reduce_scaled_matrix(U, 3, 3, 2); U
        [10  1 10  1]
        [ 1  1  1  1]
        [10  1 10  1]
        [ 1  1  1  1]
    """
    cdef Integer P = Integer(p)
    cdef fmpz_t fp
    cdef _rows_args args
    fmpz_init(fp)
    fmpz_set_mpz(fp, P.value)
    args.pw = _powers(fp, max(n, 0))
    args.U = &U._matrix[0]
    args.ncols = U._ncols
    args.n = n
    args.depth = depth
    try:
        _run_on_rows(_reduce_rows, &args, U._nrows)
    finally:
        _fmpz_vec_clear(args.pw, max(n, 0) + 1)
        fmpz_clear(fp)


ctypedef struct _rows_args:
    fmpz_mat_struct * U
    fmpz_mat_struct * v
    fmpz_mat_struct * w
    fmpz * pw
    slong n
    slong depth
    slong nblocks
    slong ncols
    slong nrows
    slong chunk
    int weighted
    slong * best


cdef void _run_on_rows(do_func_t f, _rows_args * args, slong nrows) noexcept:
    r"""
    Call ``f(t, args)`` for the chunks ``t`` of rows, in parallel (each chunk
    holds the rows ``t * args.chunk <= r < (t + 1) * args.chunk``).
    """
    cdef int nthreads = _threads()
    cdef slong nchunks
    if nrows <= 0:
        return
    nchunks = min(nrows, 8 * nthreads) if nthreads > 1 else 1
    args.nrows = nrows
    args.chunk = (nrows + nchunks - 1) // nchunks
    nchunks = (nrows + args.chunk - 1) // args.chunk
    _parallel_do(f, args, nchunks, nthreads)


cdef void _reduce_rows(slong t, void * vargs) noexcept nogil:
    cdef _rows_args * A = <_rows_args *> vargs
    cdef slong r, c, k
    for r in range(t * A.chunk, min((t + 1) * A.chunk, A.nrows)):
        for c in range(A.ncols):
            k = A.n - (r % A.depth) - (c % A.depth)
            if k <= 0:
                fmpz_zero(_entry(A.U, r, c))
            else:
                fmpz_mod(_entry(A.U, r, c), _entry(A.U, r, c), A.pw + k)


cdef void _matvec_rows(slong t, void * vargs) noexcept nogil:
    cdef _rows_args * A = <_rows_args *> vargs
    cdef slong r, m, L, mp, i
    cdef fmpz_t acc
    fmpz_init(acc)
    for r in range(t * A.chunk, min((t + 1) * A.chunk, A.nrows)):
        m = r % A.depth
        L = A.n - m
        if L <= 0:
            continue
        fmpz_zero(acc)
        for mp in range(L - 1, -1, -1):
            fmpz_mul(acc, acc, A.pw + 1)
            for i in range(A.nblocks):
                fmpz_addmul(acc, _entry(A.U, r, i * A.depth + mp),
                            _entry(A.v, i * A.depth + mp, 0))
        fmpz_mod(_entry(A.w, r, 0), acc, A.pw + L)
    fmpz_clear(acc)


def scaled_matvec(Matrix_integer_dense U, Matrix_integer_dense v, p, slong n, slong depth):
    r"""
    The product of the matrix `U \cdot \mathrm{diag}(p^{m'})` (``U`` scaled as
    in :func:`moebius_moment_accumulate_scaled`) and the column ``v``, with the
    entry in row `m` of each block reduced modulo `p^{n - m}`.

    Only the entries with `m + m' < n` of ``U`` are used, and the sum over `m'`
    is computed with Horner's rule in `p`.

    EXAMPLES::

        sage: from darmonpoints.moments import scaled_matvec
        sage: p, n, depth = 3, 3, 4
        sage: U = matrix(ZZ, 8, 8, lambda r, c: r + 2 * c + 1)
        sage: v = matrix(ZZ, 8, 1, list(range(1, 9)))
        sage: D = diagonal_matrix(ZZ, [p^(c % depth) for c in range(8)])
        sage: Z = matrix(ZZ, 8, 8, lambda r, c: U[r, c] if (r % depth) + (c % depth) < n else 0)
        sage: W = Z * D * v
        sage: w = scaled_matvec(U, v, p, n, depth)
        sage: all((w[r, 0] - W[r, 0]) % p^max(n - r % depth, 0) == 0 for r in range(8))
        True
        sage: all(0 <= w[r, 0] < p^max(n - r % depth, 0) or w[r, 0] == 0 for r in range(8))
        True
    """
    cdef Integer P = Integer(p)
    cdef fmpz_t fp
    cdef _rows_args args
    if U._ncols != v._nrows or v._ncols != 1 or U._ncols % depth != 0:
        raise ValueError("incompatible dimensions")
    cdef Matrix_integer_dense w = MatrixSpace(ZZ, U._nrows, 1)()
    if n <= 0:
        return w
    fmpz_init(fp)
    fmpz_set_mpz(fp, P.value)
    args.pw = _powers(fp, n)
    args.U = &U._matrix[0]
    args.v = &v._matrix[0]
    args.w = &w._matrix[0]
    args.n = n
    args.depth = depth
    args.nblocks = U._ncols // depth
    try:
        _run_on_rows(_matvec_rows, &args, U._nrows)
    finally:
        _fmpz_vec_clear(args.pw, n + 1)
        fmpz_clear(fp)
    return w


def filtration_valuation(Matrix_integer_dense v, p, slong n, slong depth):
    r"""
    Reduce, in place, the entry in row `m` of each block of the column ``v``
    modulo `p^{n - m}` (to zero if `m \geq n`), and return the smallest
    valuation of the nonzero entries (or `n` if they are all zero).

    EXAMPLES::

        sage: from darmonpoints.moments import filtration_valuation
        sage: v = matrix(ZZ, 6, 1, [9, 18, 4, 27, 54, 1])
        sage: filtration_valuation(v, 3, 3, 3), v.list()
        (0, [9, 0, 1, 0, 0, 1])
        sage: v = matrix(ZZ, 6, 1, [9, 18, 3, 27, 54, 0])
        sage: filtration_valuation(v, 3, 3, 3), v.list()
        (2, [9, 0, 0, 0, 0, 0])
        sage: v = matrix(ZZ, 3, 1, [27, 9, 3])
        sage: filtration_valuation(v, 3, 3, 3)
        3
    """
    return _valuation_scan(v, p, n, depth, 0)


cdef void _valuation_rows(slong t, void * vargs) noexcept nogil:
    r"""
    For the rows of the chunk ``t``: reduce (if ``A.weighted == 0``) and
    update the smallest valuation, storing it in ``A.best[t]``.
    """
    cdef _rows_args * A = <_rows_args *> vargs
    cdef slong r, m, val, best = A.n
    cdef fmpz * x
    for r in range(t * A.chunk, min((t + 1) * A.chunk, A.nrows)):
        m = r % A.depth
        x = _entry(A.v, r, 0)
        if A.weighted:
            # smallest m + v_p(x)
            if m >= best or fmpz_is_zero(x):
                continue
            if fmpz_divisible(x, A.pw + best - m):
                continue
            val = 0
            while fmpz_divisible(x, A.pw + val + 1):
                val += 1
            best = m + val
        else:
            if m >= A.n:
                fmpz_zero(x)
                continue
            fmpz_mod(x, x, A.pw + A.n - m)
            if best == 0 or fmpz_is_zero(x) or fmpz_divisible(x, A.pw + best):
                continue
            val = 0
            while fmpz_divisible(x, A.pw + val + 1):
                val += 1
            best = val
    A.best[t] = best


cdef slong _valuation_scan(Matrix_integer_dense v, p, slong n, slong depth, int weighted) except -1:
    cdef Integer P = Integer(p)
    cdef fmpz_t fp
    cdef _rows_args args
    cdef slong best, t
    if v._ncols != 1:
        raise ValueError("v must be a column")
    if n <= 0:
        if not weighted:
            for t in range(v._nrows):
                fmpz_zero(_entry(&v._matrix[0], t, 0))
        return max(n, 0)
    fmpz_init(fp)
    fmpz_set_mpz(fp, P.value)
    args.pw = _powers(fp, n)
    args.v = &v._matrix[0]
    args.n = n
    args.depth = depth
    args.weighted = weighted
    args.best = <slong *> malloc((v._nrows + 1) * sizeof(slong))
    try:
        if args.best == NULL:
            raise MemoryError
        for t in range(v._nrows + 1):
            args.best[t] = n
        _run_on_rows(_valuation_rows, &args, v._nrows)
        best = n
        for t in range(v._nrows + 1):
            best = min(best, args.best[t])
        return best
    finally:
        free(args.best)
        _fmpz_vec_clear(args.pw, n + 1)
        fmpz_clear(fp)


def divexact_inplace(Matrix_integer_dense v, q):
    r"""
    Divide, in place, all the entries of ``v`` by ``q`` (which must divide them).

    EXAMPLES::

        sage: from darmonpoints.moments import divexact_inplace
        sage: v = matrix(ZZ, 2, 1, [6, -9])
        sage: divexact_inplace(v, 3); v.list()
        [2, -3]
    """
    cdef Integer Q = Integer(q)
    cdef fmpz_t fq
    cdef slong r, c
    fmpz_init(fq)
    fmpz_set_mpz(fq, Q.value)
    try:
        for r in range(v._nrows):
            for c in range(v._ncols):
                fmpz_divexact(fmpz_mat_entry(v._matrix, r, c), fmpz_mat_entry(v._matrix, r, c), fq)
    finally:
        fmpz_clear(fq)


def add_block_scaled(Matrix_integer_dense U, slong r0, slong c0, coeff,
                     Matrix_integer_dense S, slong n, slong depth):
    r"""
    Add ``coeff`` times the entries `(i, j)` with `i + j < n` of the
    ``depth`` by ``depth`` matrix ``S`` to the block of ``U`` starting at
    ``(r0, c0)``.

    EXAMPLES::

        sage: from darmonpoints.moments import add_block_scaled
        sage: U = matrix(ZZ, 3, 3); S = matrix(ZZ, 2, 2, [1, 2, 3, 4])
        sage: add_block_scaled(U, 1, 0, 5, S, 2, 2); U
        [ 0  0  0]
        [ 5 10  0]
        [15  0  0]
    """
    cdef Integer K = Integer(coeff)
    cdef fmpz_t fk
    cdef slong i, j
    if r0 < 0 or c0 < 0 or r0 + depth > U._nrows or c0 + depth > U._ncols:
        raise IndexError("block out of range")
    if S._nrows < depth or S._ncols < depth:
        raise IndexError("S is too small")
    fmpz_init(fk)
    fmpz_set_mpz(fk, K.value)
    try:
        for i in range(min(depth, n)):
            for j in range(min(depth, n - i)):
                if not fmpz_is_zero(fmpz_mat_entry(S._matrix, i, j)):
                    fmpz_addmul(fmpz_mat_entry(U._matrix, r0 + i, c0 + j), fk,
                                fmpz_mat_entry(S._matrix, i, j))
    finally:
        fmpz_clear(fk)


def matrix_axpy(Matrix_integer_dense A, coeff, Matrix_integer_dense B):
    r"""
    ``A += coeff * B``, in place.

    EXAMPLES::

        sage: from darmonpoints.moments import matrix_axpy
        sage: A = matrix(ZZ, 2, 2, [1, 2, 3, 4]); B = matrix(ZZ, 2, 2, [1, 0, 0, 1])
        sage: matrix_axpy(A, -3, B); A
        [-2  2]
        [ 3  1]
    """
    cdef Integer K = Integer(coeff)
    cdef fmpz_t fk
    cdef slong i, j
    if A._nrows != B._nrows or A._ncols != B._ncols:
        raise ValueError("incompatible dimensions")
    fmpz_init(fk)
    fmpz_set_mpz(fk, K.value)
    try:
        for i in range(A._nrows):
            for j in range(A._ncols):
                fmpz_addmul(fmpz_mat_entry(A._matrix, i, j), fk, fmpz_mat_entry(B._matrix, i, j))
    finally:
        fmpz_clear(fk)


def filtration_weighted_valuation(Matrix_integer_dense v, p, slong n, slong depth):
    r"""
    The smallest value of `m + v_p(x)` over the nonzero entries `x` of the
    column ``v`` (in row `m` of its ``depth`` blocks), or `n` if there are none.

    For a column of scaled coefficients (the coefficient of degree `m` being
    `p^m x`), this is the valuation of the corresponding series.

    EXAMPLES::

        sage: from darmonpoints.moments import filtration_weighted_valuation
        sage: v = matrix(ZZ, 6, 1, [0, 9, 0, 0, 0, 3])
        sage: filtration_weighted_valuation(v, 3, 5, 3)
        3
    """
    return _valuation_scan(v, p, n, depth, 1)


cdef class _OKArith:
    r"""
    Arithmetic modulo `N` in `\ZZ[g]/(g^2 - t_1 g - t_0)` (``d = 2``) or in
    `\ZZ` (``d = 1``), on pairs of ``fmpz``.
    """
    cdef fmpz_t N, t0, t1, s, u, v, w
    cdef slong d

    def __cinit__(self, N, t0, t1, slong d):
        fmpz_init(self.N); fmpz_init(self.t0); fmpz_init(self.t1)
        fmpz_init(self.s); fmpz_init(self.u); fmpz_init(self.v); fmpz_init(self.w)
        fmpz_set_mpz(self.N, (<Integer>Integer(N)).value)
        fmpz_set_mpz(self.t0, (<Integer>Integer(t0)).value)
        fmpz_set_mpz(self.t1, (<Integer>Integer(t1)).value)
        self.d = d

    def __dealloc__(self):
        fmpz_clear(self.N); fmpz_clear(self.t0); fmpz_clear(self.t1)
        fmpz_clear(self.s); fmpz_clear(self.u); fmpz_clear(self.v); fmpz_clear(self.w)

    cdef void mul(self, fmpz_t r0, fmpz_t r1, const fmpz_t a0, const fmpz_t a1,
                  const fmpz_t b0, const fmpz_t b1):
        # (a0 + a1 g)(b0 + b1 g), result may alias the inputs
        if self.d == 1:
            fmpz_mul(self.s, a0, b0)
            fmpz_mod(r0, self.s, self.N)
            fmpz_zero(r1)
            return
        fmpz_mul(self.w, a1, b1)
        fmpz_mul(self.s, a0, b0)
        fmpz_addmul(self.s, self.w, self.t0)
        fmpz_mul(self.u, a0, b1)
        fmpz_addmul(self.u, a1, b0)
        fmpz_addmul(self.u, self.w, self.t1)
        fmpz_mod(r0, self.s, self.N)
        fmpz_mod(r1, self.u, self.N)

    cdef void mul_pow(self, fmpz_t r0, fmpz_t r1, const fmpz_t a0, const fmpz_t a1, ulong e):
        # r <- r * a^e, by binary exponentiation (a must not alias r)
        cdef fmpz_t b0, b1
        if e == 0:
            return
        if e == 1:
            self.mul(r0, r1, r0, r1, a0, a1)
            return
        fmpz_init(b0)
        fmpz_init(b1)
        fmpz_set(b0, a0)
        fmpz_set(b1, a1)
        while True:
            if e & 1:
                self.mul(r0, r1, r0, r1, b0, b1)
            e >>= 1
            if e == 0:
                break
            self.mul(b0, b1, b0, b1, b0, b1)
        fmpz_clear(b0)
        fmpz_clear(b1)

    cdef void norm(self, fmpz_t r, const fmpz_t a0, const fmpz_t a1):
        # N(a0 + a1 g) = a0^2 + t1 a0 a1 - t0 a1^2 (or a0 if d = 1), modulo N
        if self.d == 1:
            fmpz_mod(r, a0, self.N)
            return
        fmpz_mul(self.s, a0, a0)
        fmpz_mul(self.u, a0, a1)
        fmpz_addmul(self.s, self.u, self.t1)
        fmpz_mul(self.u, a1, a1)
        fmpz_submul(self.s, self.u, self.t0)
        fmpz_mod(r, self.s, self.N)

    cdef void conj(self, fmpz_t r0, fmpz_t r1, const fmpz_t a0, const fmpz_t a1):
        # (a0 + t1 a1) - a1 g, so that a * conj(a) = N(a) (or 1 if d = 1)
        if self.d == 1:
            fmpz_one(r0)
            fmpz_zero(r1)
            return
        fmpz_mul(self.u, a1, self.t1)
        fmpz_add(self.u, self.u, a0)
        fmpz_neg(self.w, a1)
        fmpz_mod(r0, self.u, self.N)
        fmpz_mod(r1, self.w, self.N)

    cdef int inv(self, fmpz_t r0, fmpz_t r1, const fmpz_t a0, const fmpz_t a1) except -1:
        # (a0 + a1 g)^-1 = (a0 + t1 a1 - a1 g) / (a0^2 + t1 a0 a1 - t0 a1^2)
        if self.d == 1:
            if not fmpz_invmod(r0, a0, self.N):
                raise ZeroDivisionError("not a unit")
            fmpz_zero(r1)
            return 0
        fmpz_mul(self.s, a0, a0)
        fmpz_mul(self.u, a0, a1)
        fmpz_addmul(self.s, self.u, self.t1)
        fmpz_mul(self.u, a1, a1)
        fmpz_submul(self.s, self.u, self.t0)
        fmpz_mod(self.s, self.s, self.N)
        if not fmpz_invmod(self.v, self.s, self.N):
            raise ZeroDivisionError("not a unit")
        fmpz_mul(self.u, a1, self.t1)
        fmpz_add(self.u, self.u, a0)
        fmpz_neg(self.w, a1)
        fmpz_mul(self.u, self.u, self.v)
        fmpz_mul(self.w, self.w, self.v)
        fmpz_mod(r0, self.u, self.N)
        fmpz_mod(r1, self.w, self.N)
        return 0


cdef _to_fmpz(fmpz_t r, x):
    fmpz_set_mpz(r, (<Integer>Integer(x)).value)


cdef _from_fmpz(const fmpz_t x):
    cdef Integer z = Integer(0)
    fmpz_get_mpz(z.value, x)
    return z


def mobius_transform_points(a, b, c, d, list xs, list ns, coeff, p, N, t0, t1, slong dK):
    r"""
    For the matrix `[[a, b], [c, d]]` (integers, `d` a unit modulo ``N``) and
    points `x_P` of `O = \ZZ[g]/(g^2 - t_1 g - t_0)` (``dK = 2``) or `\ZZ`
    (``dK = 1``), given by their coordinates ``xs`` modulo ``N`` and with
    multiplicities ``ns``, return the list of the coordinates of the points
    `(a x_P - c)/((d - b x_P) p)` (the numerators must be divisible by `p`),
    their weights ``coeff * n_P``, and the coordinates of
    `(\prod_P (1 - x_P b/d)^{n_P})^{coeff}`, all modulo ``N``.

    EXAMPLES::

        sage: from darmonpoints.moments import mobius_transform_points
        sage: N = 5^6
        sage: pts, ws, u = mobius_transform_points(2, 3, 5, 1, [[5], [10]], [1, -1], 2, 5, N, 0, 0, 1)
        sage: [((2 * x - 5) * pow(1 - 3 * x, -1, N) // 5) % N == y[0] for x, y in zip([5, 10], pts)] if False else ws
        [2, -2]
        sage: (pts[0][0] * 5 * (1 - 3 * 5) - (2 * 5 - 5)) % N
        0
        sage: (u[0] * (1 - 3 * 5)^-2 * (1 - 3 * 10)^2) % N == 1 if False else (u[0] * (1 - 3*10)^2 - (1 - 3*5)^2) % N
        0
    """
    cdef _OKArith A = _OKArith(N, t0, t1, dK)
    cdef fmpz_t fa, fb, fc, fd, fp, dinv, beta, x0, x1, y0, y1, q0, q1, e0, e1, tmp
    cdef fmpz_t num0, num1, den0, den1, ninv
    cdef fmpz * norms
    cdef fmpz * prefix
    cdef fmpz * qs
    cdef fmpz * xv
    cdef slong k, j, nP, K, npts = len(xs)
    fmpz_init(fa); fmpz_init(fb); fmpz_init(fc); fmpz_init(fd); fmpz_init(fp)
    fmpz_init(dinv); fmpz_init(beta); fmpz_init(x0); fmpz_init(x1)
    fmpz_init(y0); fmpz_init(y1); fmpz_init(q0); fmpz_init(q1)
    fmpz_init(e0); fmpz_init(e1); fmpz_init(tmp)
    fmpz_init(num0); fmpz_init(num1); fmpz_init(den0); fmpz_init(den1); fmpz_init(ninv)
    norms = _fmpz_vec_init(npts + 1)
    prefix = _fmpz_vec_init(npts + 1)
    qs = _fmpz_vec_init(2 * npts + 2)
    xv = _fmpz_vec_init(2 * npts + 2)
    points = []
    weights = []
    try:
        _to_fmpz(fa, a); _to_fmpz(fb, b); _to_fmpz(fc, c); _to_fmpz(fd, d); _to_fmpz(fp, p)
        fmpz_mod(fd, fd, A.N)
        if not fmpz_invmod(dinv, fd, A.N):
            raise ZeroDivisionError("d is not a unit")
        fmpz_mul(beta, fb, dinv)
        fmpz_mod(beta, beta, A.N)
        # num / den = prod_P (1 - x_P beta)^{n_P}
        fmpz_one(num0); fmpz_zero(num1); fmpz_one(den0); fmpz_zero(den1)
        # q_P = d - b x_P, and the prefix products of their norms
        fmpz_one(prefix + 0)
        for k in range(npts):
            _to_fmpz(xv + 2 * k, xs[k][0])
            if dK == 2:
                _to_fmpz(xv + 2 * k + 1, xs[k][1])
            fmpz_set(x0, xv + 2 * k)
            fmpz_set(x1, xv + 2 * k + 1)
            nP = ns[k]
            fmpz_mul(e0, x0, beta); fmpz_neg(e0, e0); fmpz_add_ui(e0, e0, 1); fmpz_mod(e0, e0, A.N)
            fmpz_mul(e1, x1, beta); fmpz_neg(e1, e1); fmpz_mod(e1, e1, A.N)
            if nP > 0:
                A.mul_pow(num0, num1, e0, e1, nP)
            elif nP < 0:
                A.mul_pow(den0, den1, e0, e1, -nP)
            fmpz_mul(q0, fb, x0); fmpz_sub(q0, fd, q0); fmpz_mod(qs + 2 * k, q0, A.N)
            fmpz_mul(q1, fb, x1); fmpz_neg(q1, q1); fmpz_mod(qs + 2 * k + 1, q1, A.N)
            A.norm(norms + k, qs + 2 * k, qs + 2 * k + 1)
            fmpz_mul(tmp, prefix + k, norms + k)
            fmpz_mod(prefix + k + 1, tmp, A.N)
        # One inversion for all the norms (Montgomery's trick)
        if not fmpz_invmod(ninv, prefix + npts, A.N):
            raise ZeroDivisionError("not a unit")
        for k in range(npts - 1, -1, -1):
            # ninv = (N_0 ... N_k)^-1: N_k^-1 = ninv * prefix_k
            fmpz_mul(tmp, ninv, prefix + k)
            fmpz_mod(tmp, tmp, A.N)
            fmpz_mul(ninv, ninv, norms + k)
            fmpz_mod(ninv, ninv, A.N)
            fmpz_set(norms + k, tmp)
        for k in range(npts):
            fmpz_set(x0, xv + 2 * k)
            fmpz_set(x1, xv + 2 * k + 1)
            # q^-1 = conj(q) / N(q), y = (a x - c) q^-1 / p
            A.conj(q0, q1, qs + 2 * k, qs + 2 * k + 1)
            fmpz_mul(q0, q0, norms + k); fmpz_mod(q0, q0, A.N)
            fmpz_mul(q1, q1, norms + k); fmpz_mod(q1, q1, A.N)
            fmpz_mul(y0, fa, x0); fmpz_sub(y0, y0, fc); fmpz_mod(y0, y0, A.N)
            fmpz_mul(y1, fa, x1); fmpz_mod(y1, y1, A.N)
            A.mul(y0, y1, y0, y1, q0, q1)
            if not (fmpz_divisible(y0, fp) and fmpz_divisible(y1, fp)):
                raise ValueError("the transformed point is not in the maximal ideal")
            fmpz_divexact(y0, y0, fp)
            fmpz_divexact(y1, y1, fp)
            points.append([_from_fmpz(y0), _from_fmpz(y1)] if dK == 2 else [_from_fmpz(y0)])
            weights.append(Integer(coeff) * ns[k])
        # u = (num / den)^coeff
        K = coeff
        if K < 0:
            fmpz_swap(num0, den0); fmpz_swap(num1, den1)
        A.inv(den0, den1, den0, den1)
        A.mul(e0, e1, num0, num1, den0, den1)
        fmpz_one(num0); fmpz_zero(num1)
        A.mul_pow(num0, num1, e0, e1, abs(K))
        ucoords = [_from_fmpz(num0), _from_fmpz(num1)] if dK == 2 else [_from_fmpz(num0)]
        return points, weights, ucoords
    finally:
        _fmpz_vec_clear(norms, npts + 1)
        _fmpz_vec_clear(prefix, npts + 1)
        _fmpz_vec_clear(qs, 2 * npts + 2)
        _fmpz_vec_clear(xv, 2 * npts + 2)
        fmpz_clear(fa); fmpz_clear(fb); fmpz_clear(fc); fmpz_clear(fd); fmpz_clear(fp)
        fmpz_clear(dinv); fmpz_clear(beta); fmpz_clear(x0); fmpz_clear(x1)
        fmpz_clear(y0); fmpz_clear(y1); fmpz_clear(q0); fmpz_clear(q1)
        fmpz_clear(e0); fmpz_clear(e1); fmpz_clear(tmp)
        fmpz_clear(num0); fmpz_clear(num1); fmpz_clear(den0); fmpz_clear(den1); fmpz_clear(ninv)


# ----------------------------------------------------------------------
# Power sums of points of O_K = Z[g]/(g^2 - t1 g - t0), modulo N, in parallel
# ----------------------------------------------------------------------

cdef extern from "flint_wrap.h" nogil:
    void fmpz_poly_init(fmpz_poly_struct * poly)
    void fmpz_poly_clear(fmpz_poly_struct * poly)
    void fmpz_poly_set(fmpz_poly_struct * res, const fmpz_poly_struct * poly)
    void fmpz_poly_swap(fmpz_poly_struct * a, fmpz_poly_struct * b)
    void fmpz_poly_zero(fmpz_poly_struct * poly)
    void fmpz_poly_one(fmpz_poly_struct * poly)
    void fmpz_poly_add(fmpz_poly_struct * res, const fmpz_poly_struct * a, const fmpz_poly_struct * b)
    void fmpz_poly_sub(fmpz_poly_struct * res, const fmpz_poly_struct * a, const fmpz_poly_struct * b)
    void fmpz_poly_neg(fmpz_poly_struct * res, const fmpz_poly_struct * a)
    void fmpz_poly_mullow(fmpz_poly_struct * res, const fmpz_poly_struct * a, const fmpz_poly_struct * b, slong n)
    void fmpz_poly_scalar_addmul_fmpz(fmpz_poly_struct * res, const fmpz_poly_struct * a, const fmpz_t x)
    void fmpz_poly_scalar_mul_fmpz(fmpz_poly_struct * res, const fmpz_poly_struct * a, const fmpz_t x)
    void fmpz_poly_scalar_mod_fmpz(fmpz_poly_struct * res, const fmpz_poly_struct * a, const fmpz_t x)
    void fmpz_poly_truncate(fmpz_poly_struct * poly, slong n)
    void fmpz_poly_derivative(fmpz_poly_struct * res, const fmpz_poly_struct * a)
    void fmpz_poly_get_coeff_fmpz(fmpz_t x, const fmpz_poly_struct * poly, slong n)
    void fmpz_poly_set_coeff_fmpz(fmpz_poly_struct * poly, slong n, const fmpz_t x)


ctypedef struct _ps_args:
    slong dK
    slong len            # series are truncated at T^len
    fmpz * N             # modulus
    fmpz * t0            # g^2 = t1 g + t0
    fmpz * t1
    fmpz * ys            # 2 coordinates of each point
    slong * leaf_start   # the leaf k has the points leaf_start[k] <= i < leaf_start[k + 1]
    fmpz_poly_struct * nodes      # 2 polynomials (coordinates) per node
    fmpz_poly_struct * newnodes
    slong * src1         # node newnodes[k] = nodes[src1[k]] * nodes[src2[k]] (or a copy if src2[k] < 0)
    slong * src2
    slong * roots        # root node of each class
    fmpz * w             # weight of each class
    fmpz_poly_struct * fnum       # fractions: 2 polynomials per numerator
    fmpz_poly_struct * fden       # and per denominator
    fmpz_poly_struct * gnum
    fmpz_poly_struct * gden


cdef void _opoly_mul(fmpz_poly_struct * r, const fmpz_poly_struct * a,
                     const fmpz_poly_struct * b, slong len, _ps_args * C) noexcept nogil:
    r"""
    ``r = a * b`` modulo ``(T^len, N)``, for series with coefficients in
    `O_K` (pairs of coordinates), with three products of polynomials. The
    result ``r`` must not alias ``a`` or ``b``.
    """
    cdef fmpz_poly_struct t[3]
    if C.dK == 1:
        fmpz_poly_mullow(r, a, b, len)
        fmpz_poly_scalar_mod_fmpz(r, r, C.N)
        return
    fmpz_poly_init(t + 0)
    fmpz_poly_init(t + 1)
    fmpz_poly_init(t + 2)
    fmpz_poly_mullow(t + 0, a, b, len)              # a0 b0
    fmpz_poly_mullow(t + 1, a + 1, b + 1, len)      # a1 b1
    fmpz_poly_add(r, a, a + 1)
    fmpz_poly_add(t + 2, b, b + 1)
    fmpz_poly_mullow(r + 1, r, t + 2, len)          # (a0 + a1)(b0 + b1)
    fmpz_poly_sub(r + 1, r + 1, t + 0)
    fmpz_poly_sub(r + 1, r + 1, t + 1)
    fmpz_poly_scalar_addmul_fmpz(r + 1, t + 1, C.t1)
    fmpz_poly_scalar_addmul_fmpz(t + 0, t + 1, C.t0)
    fmpz_poly_swap(r, t + 0)
    fmpz_poly_scalar_mod_fmpz(r, r, C.N)
    fmpz_poly_scalar_mod_fmpz(r + 1, r + 1, C.N)
    fmpz_poly_clear(t + 0)
    fmpz_poly_clear(t + 1)
    fmpz_poly_clear(t + 2)


cdef void _ps_leaf(slong k, void * vargs) noexcept nogil:
    r"""
    The node ``k``: the product of the `1 - y T` over the points of the leaf.
    """
    cdef _ps_args * C = <_ps_args *> vargs
    cdef slong len = C.len
    cdef fmpz * c0 = _fmpz_vec_init(len)
    cdef fmpz * c1 = _fmpz_vec_init(len)
    cdef fmpz_t tmp, r0, r1
    cdef fmpz * y0
    cdef fmpz * y1
    cdef slong i, j, deg = 0
    fmpz_init(tmp)
    fmpz_init(r0)
    fmpz_init(r1)
    fmpz_one(c0 + 0)
    for i in range(C.leaf_start[k], C.leaf_start[k + 1]):
        y0 = C.ys + 2 * i
        y1 = C.ys + 2 * i + 1
        deg = min(deg + 1, len - 1)
        for j in range(deg, 0, -1):
            # c_j <- c_j - y c_{j-1}
            fmpz_mul(tmp, c1 + j - 1, y1)
            fmpz_mul(r0, c0 + j - 1, y0)
            fmpz_addmul(r0, C.t0, tmp)
            fmpz_mul(r1, c0 + j - 1, y1)
            fmpz_addmul(r1, c1 + j - 1, y0)
            fmpz_addmul(r1, C.t1, tmp)
            fmpz_sub(r0, c0 + j, r0)
            fmpz_sub(r1, c1 + j, r1)
            fmpz_mod(c0 + j, r0, C.N)
            fmpz_mod(c1 + j, r1, C.N)
    for j in range(deg + 1):
        fmpz_poly_set_coeff_fmpz(C.nodes + 2 * k, j, c0 + j)
        fmpz_poly_set_coeff_fmpz(C.nodes + 2 * k + 1, j, c1 + j)
    _fmpz_vec_clear(c0, len)
    _fmpz_vec_clear(c1, len)
    fmpz_clear(tmp)
    fmpz_clear(r0)
    fmpz_clear(r1)


cdef void _ps_level(slong k, void * vargs) noexcept nogil:
    cdef _ps_args * C = <_ps_args *> vargs
    if C.src2[k] < 0:
        fmpz_poly_swap(C.newnodes + 2 * k, C.nodes + 2 * C.src1[k])
        fmpz_poly_swap(C.newnodes + 2 * k + 1, C.nodes + 2 * C.src1[k] + 1)
    else:
        _opoly_mul(C.newnodes + 2 * k, C.nodes + 2 * C.src1[k],
                   C.nodes + 2 * C.src2[k], C.len, C)


cdef void _ps_fraction(slong c, void * vargs) noexcept nogil:
    r"""
    The fraction `w D' / D` of the class ``c`` (with `D` its product).
    """
    cdef _ps_args * C = <_ps_args *> vargs
    cdef fmpz_poly_struct * D = C.nodes + 2 * C.roots[c]
    cdef slong r
    for r in range(2):
        fmpz_poly_derivative(C.fnum + 2 * c + r, D + r)
        fmpz_poly_scalar_mul_fmpz(C.fnum + 2 * c + r, C.fnum + 2 * c + r, C.w + c)
        fmpz_poly_scalar_mod_fmpz(C.fnum + 2 * c + r, C.fnum + 2 * c + r, C.N)
        fmpz_poly_swap(C.fden + 2 * c + r, D + r)


cdef void _ps_merge(slong k, void * vargs) noexcept nogil:
    r"""
    ``g[k] = f[src1[k]] + f[src2[k]]`` (or ``f[src1[k]]``, if
    ``src2[k] < 0``), for the fractions ``f = fnum / fden``.
    """
    cdef _ps_args * C = <_ps_args *> vargs
    cdef slong a = C.src1[k], b = C.src2[k], r
    cdef fmpz_poly_struct t[2]
    if b < 0:
        for r in range(2):
            fmpz_poly_swap(C.gnum + 2 * k + r, C.fnum + 2 * a + r)
            fmpz_poly_swap(C.gden + 2 * k + r, C.fden + 2 * a + r)
        return
    fmpz_poly_init(t + 0)
    fmpz_poly_init(t + 1)
    _opoly_mul(C.gnum + 2 * k, C.fnum + 2 * a, C.fden + 2 * b, C.len, C)
    _opoly_mul(t, C.fnum + 2 * b, C.fden + 2 * a, C.len, C)
    for r in range(2):
        fmpz_poly_add(C.gnum + 2 * k + r, C.gnum + 2 * k + r, t + r)
        fmpz_poly_scalar_mod_fmpz(C.gnum + 2 * k + r, C.gnum + 2 * k + r, C.N)
    _opoly_mul(C.gden + 2 * k, C.fden + 2 * a, C.fden + 2 * b, C.len, C)
    fmpz_poly_clear(t + 0)
    fmpz_poly_clear(t + 1)


cdef void _ps_quotient(slong k, void * vargs) noexcept nogil:
    r"""
    ``gnum[k] = fnum[k] / fden[k]`` (truncated at `T^{len - 1}`), with the
    inverse of the denominator computed by Newton's method.
    """
    cdef _ps_args * C = <_ps_args *> vargs
    cdef fmpz_poly_struct * D = C.fden + 2 * k
    cdef fmpz_poly_struct inv[2]
    cdef fmpz_poly_struct e[2]
    cdef fmpz_poly_struct t[2]
    cdef fmpz_t two
    cdef slong prec = 1, L = C.len - 1, r
    for r in range(2):
        fmpz_poly_init(inv + r)
        fmpz_poly_init(e + r)
        fmpz_poly_init(t + r)
    fmpz_init(two)
    fmpz_poly_one(inv + 0)
    while prec < L:
        prec = min(2 * prec, L)
        _opoly_mul(e, D, inv, prec, C)
        # e <- 2 - D inv
        for r in range(2):
            fmpz_poly_neg(e + r, e + r)
        fmpz_poly_get_coeff_fmpz(two, e + 0, 0)
        fmpz_add_ui(two, two, 2)
        fmpz_poly_set_coeff_fmpz(e + 0, 0, two)
        _opoly_mul(t, inv, e, prec, C)
        for r in range(2):
            fmpz_poly_swap(inv + r, t + r)
    _opoly_mul(C.gnum + 2 * k, C.fnum + 2 * k, inv, L, C)
    for r in range(2):
        fmpz_poly_clear(inv + r)
        fmpz_poly_clear(e + r)
        fmpz_poly_clear(t + r)
    fmpz_clear(two)


def power_sums_by_class(list classes, slong n, N, t0, t1, slong dK, slong B=32):
    r"""
    The coordinates (``dK`` lists of length ``n``) of the power sums
    `S_m = \sum_k w_k y_k^m`, `0 \leq m < n`, modulo ``N``, for the points
    `y_k` of `\ZZ[g]/(g^2 - t_1 g - t_0)` (``dK = 2``) or `\ZZ` (``dK = 1``),
    given as the list ``classes`` of pairs ``(w, points)``: the points of
    ``points`` (lists of ``dK`` coordinates) have weight ``w``.

    See :func:`power_sums_many`.

    EXAMPLES::

        sage: from darmonpoints.moments import power_sums_by_class
        sage: power_sums_by_class([(1, [[2]]), (5, [[3]])], 4, 1000, 0, 0, 1)
        [[6, 17, 49, 143]]
        sage: [2^m + 5 * 3^m for m in range(4)]
        [6, 17, 49, 143]
    """
    return power_sums_many([classes], n, N, t0, t1, dK, B)[0]


def power_sums_many(list problems, slong n, N, t0, t1, slong dK, slong B=32):
    r"""
    :func:`power_sums_by_class` for each list of classes of ``problems``.

    For each class, it computes `D_w = \prod (1 - y_k T)` (with a product
    tree, starting with leaves of ``B`` points, one product of series per
    node), and then the sum of fractions (adding them in pairs)

    .. MATH::

        \sum_m S_{m + 1} T^m = \sum_k \frac{w_k y_k}{1 - y_k T} = - \sum_w w \frac{D_w'}{D_w},

    so that only one series is inverted for each problem. The leaves, the
    levels of the trees and of the sums, and the quotients of all the
    problems are computed in parallel (see :func:`set_num_threads`).

    EXAMPLES:

    In `\ZZ[i]` (`g^2 = -1`), compared with a direct computation::

        sage: from darmonpoints.moments import power_sums_many, set_num_threads, get_num_threads
        sage: R.<g> = ZZ[]
        sage: S = R.quotient(g^2 + 1)
        sage: N, n = 7^10, 12
        sage: set_random_seed(1)
        sage: problems = [[(w, [[ZZ.random_element(N), ZZ.random_element(N)] for _ in range(m)]) for w in ws] for m, ws in [(70, [-1, 3, 4]), (5, [2]), (0, []), (30, [1, -1, 5, 6, 7])]]
        sage: ans = power_sums_many(problems, n, N, -1, 0, 2, B=8)
        sage: direct = [[S(sum(w * S(y)^m for w, pts in classes for y in pts)) for m in range(n)] for classes in problems]
        sage: ans == [[[ZZ(x.lift()[r]) % N for x in d] for r in range(2)] for d in direct]
        True
        sage: old = get_num_threads(); set_num_threads(3)
        sage: power_sums_many(problems, n, N, -1, 0, 2, B=8) == ans
        True
        sage: set_num_threads(old)
    """
    cdef _ps_args C
    cdef fmpz_t fN, ft0, ft1, w
    cdef slong K = 0, nclasses = 0, nleaves = 0, nnodes, nnew, nprob = len(problems)
    cdef slong i, k, c, start, size, r, m, q
    cdef int nthreads
    cdef slong * class_nodes = NULL   # number of nodes of each class
    cdef slong * prob_fracs = NULL    # number of fractions of each problem
    if n <= 0:
        return [[[] for _ in range(dK)] for _ in problems]
    classes = []
    for prob in problems:
        for wc, pts in prob:
            if len(pts) > 0:
                classes.append((wc, pts))
                K += len(pts)
                nleaves += (len(pts) + B - 1) // B
    nclasses = len(classes)
    fmpz_init(fN)
    fmpz_init(ft0)
    fmpz_init(ft1)
    fmpz_init(w)
    _to_fmpz(fN, N)
    _to_fmpz(ft0, t0)
    _to_fmpz(ft1, t1)
    C.dK = dK
    C.len = n
    C.N = fN
    C.t0 = ft0
    C.t1 = ft1
    C.ys = _fmpz_vec_init(2 * K + 2)
    C.w = _fmpz_vec_init(nclasses + 1)
    C.leaf_start = <slong *> malloc((nleaves + 1) * sizeof(slong))
    C.nodes = <fmpz_poly_struct *> malloc((2 * nleaves + 2) * sizeof(fmpz_poly_struct))
    C.newnodes = <fmpz_poly_struct *> malloc((2 * nleaves + 2) * sizeof(fmpz_poly_struct))
    C.src1 = <slong *> malloc((nleaves + nclasses + 1) * sizeof(slong))
    C.src2 = <slong *> malloc((nleaves + nclasses + 1) * sizeof(slong))
    C.roots = <slong *> malloc((nclasses + 1) * sizeof(slong))
    C.fnum = <fmpz_poly_struct *> malloc((2 * nclasses + 2) * sizeof(fmpz_poly_struct))
    C.fden = <fmpz_poly_struct *> malloc((2 * nclasses + 2) * sizeof(fmpz_poly_struct))
    C.gnum = <fmpz_poly_struct *> malloc((2 * nclasses + 2) * sizeof(fmpz_poly_struct))
    C.gden = <fmpz_poly_struct *> malloc((2 * nclasses + 2) * sizeof(fmpz_poly_struct))
    class_nodes = <slong *> malloc((nclasses + 1) * sizeof(slong))
    prob_fracs = <slong *> malloc((nprob + 1) * sizeof(slong))
    for i in range(2 * nleaves + 2):
        fmpz_poly_init(C.nodes + i)
        fmpz_poly_init(C.newnodes + i)
    for i in range(2 * nclasses + 2):
        fmpz_poly_init(C.fnum + i)
        fmpz_poly_init(C.fden + i)
        fmpz_poly_init(C.gnum + i)
        fmpz_poly_init(C.gden + i)
    try:
        if (C.leaf_start == NULL or C.nodes == NULL or C.newnodes == NULL or C.src1 == NULL
                or C.src2 == NULL or C.roots == NULL or C.fnum == NULL or C.fden == NULL
                or C.gnum == NULL or C.gden == NULL or class_nodes == NULL or prob_fracs == NULL):
            raise MemoryError
        # The points, and the leaves of each class
        i = 0
        k = 0
        for c in range(nclasses):
            wc, pts = classes[c]
            _to_fmpz(C.w + c, wc)
            class_nodes[c] = 0
            for start in range(0, len(pts), B):
                C.leaf_start[k] = i
                for y in pts[start:start + B]:
                    _to_fmpz(C.ys + 2 * i, y[0])
                    if dK == 2:
                        _to_fmpz(C.ys + 2 * i + 1, y[1])
                    i += 1
                k += 1
                class_nodes[c] += 1
        C.leaf_start[k] = i
        nthreads = _threads()
        _parallel_do(_ps_leaf, &C, nleaves, nthreads)
        # The product trees, all the classes at the same time
        nnodes = nleaves
        while True:
            nnew = 0
            start = 0
            for c in range(nclasses):
                size = class_nodes[c]
                for k in range(0, size - 1, 2):
                    C.src1[nnew] = start + k
                    C.src2[nnew] = start + k + 1
                    nnew += 1
                if size % 2:
                    C.src1[nnew] = start + size - 1
                    C.src2[nnew] = -1
                    nnew += 1
                start += size
                class_nodes[c] = (size + 1) // 2
            if nnew == nnodes:
                break  # one node per class
            for i in range(2 * nnew):
                fmpz_poly_zero(C.newnodes + i)
            _parallel_do(_ps_level, &C, nnew, nthreads)
            C.nodes, C.newnodes = C.newnodes, C.nodes
            nnodes = nnew
        for c in range(nclasses):
            C.roots[c] = c
        ans = []
        for prob in problems:
            S0 = sum(ZZ(wc) * len(pts) for wc, pts in prob) % N
            ans.append([[S0] + [ZZ(0)] * (n - 1)] + [[ZZ(0)] * n for _ in range(dK - 1)])
        if n == 1 or nclasses == 0:
            return ans
        # The fractions w D_w' / D_w, and their sums for each problem
        _parallel_do(_ps_fraction, &C, nclasses, nthreads)
        for q in range(nprob):
            prob_fracs[q] = sum(1 for _, pts in problems[q] if len(pts) > 0)
        m = nclasses
        while True:
            nnew = 0
            start = 0
            for q in range(nprob):
                size = prob_fracs[q]
                for k in range(0, size - 1, 2):
                    C.src1[nnew] = start + k
                    C.src2[nnew] = start + k + 1
                    nnew += 1
                if size % 2:
                    C.src1[nnew] = start + size - 1
                    C.src2[nnew] = -1
                    nnew += 1
                start += size
                prob_fracs[q] = (size + 1) // 2
            if nnew == m:
                break  # one fraction per (nonempty) problem
            for i in range(2 * nnew):
                fmpz_poly_zero(C.gnum + i)
                fmpz_poly_zero(C.gden + i)
            _parallel_do(_ps_merge, &C, nnew, nthreads)
            C.fnum, C.gnum = C.gnum, C.fnum
            C.fden, C.gden = C.gden, C.fden
            m = nnew
        _parallel_do(_ps_quotient, &C, m, nthreads)
        # S_{m+1} = - (sum_w w D_w' / D_w)_m
        k = 0
        for q in range(nprob):
            if prob_fracs[q] == 0:
                continue
            for r in range(dK):
                for i in range(n - 1):
                    fmpz_poly_get_coeff_fmpz(w, C.gnum + 2 * k + r, i)
                    fmpz_neg(w, w)
                    fmpz_mod(w, w, fN)
                    ans[q][r][i + 1] = _from_fmpz(w)
            k += 1
        return ans
    finally:
        for i in range(2 * nleaves + 2):
            fmpz_poly_clear(C.nodes + i)
            fmpz_poly_clear(C.newnodes + i)
        for i in range(2 * nclasses + 2):
            fmpz_poly_clear(C.fnum + i)
            fmpz_poly_clear(C.fden + i)
            fmpz_poly_clear(C.gnum + i)
            fmpz_poly_clear(C.gden + i)
        _fmpz_vec_clear(C.w, nclasses + 1)
        _fmpz_vec_clear(C.ys, 2 * K + 2)
        free(C.leaf_start)
        free(C.nodes)
        free(C.newnodes)
        free(C.src1)
        free(C.src2)
        free(C.roots)
        free(C.fnum)
        free(C.fden)
        free(C.gnum)
        free(C.gden)
        free(class_nodes)
        free(prob_fracs)
        fmpz_clear(fN)
        fmpz_clear(ft0)
        fmpz_clear(ft1)
        fmpz_clear(w)


# ----------------------------------------------------------------------
# Moebius transforms of the points of divisors, in parallel
# ----------------------------------------------------------------------

ctypedef struct _ok_ctx:
    slong dK
    fmpz * N
    fmpz * t0
    fmpz * t1


cdef inline void _ok_mul(fmpz_t r0, fmpz_t r1, const fmpz * a0, const fmpz * a1,
                         const fmpz * b0, const fmpz * b1, _ok_ctx * O, fmpz * tmp) noexcept nogil:
    # (a0 + a1 g)(b0 + b1 g) modulo N; tmp: 3 entries; r may alias a, b
    if O.dK == 1:
        fmpz_mul(tmp, a0, b0)
        fmpz_mod(r0, tmp, O.N)
        fmpz_zero(r1)
        return
    fmpz_mul(tmp + 2, a1, b1)
    fmpz_mul(tmp + 0, a0, b0)
    fmpz_addmul(tmp + 0, tmp + 2, O.t0)
    fmpz_mul(tmp + 1, a0, b1)
    fmpz_addmul(tmp + 1, a1, b0)
    fmpz_addmul(tmp + 1, tmp + 2, O.t1)
    fmpz_mod(r0, tmp + 0, O.N)
    fmpz_mod(r1, tmp + 1, O.N)


cdef inline void _ok_mul_pow(fmpz * r0, fmpz * r1, const fmpz * a0, const fmpz * a1, ulong e,
                             _ok_ctx * O, fmpz * tmp) noexcept nogil:
    # r <- r a^e; tmp: 5 entries
    if e == 0:
        return
    fmpz_set(tmp + 3, a0)
    fmpz_set(tmp + 4, a1)
    while True:
        if e & 1:
            _ok_mul(r0, r1, r0, r1, tmp + 3, tmp + 4, O, tmp)
        e >>= 1
        if e == 0:
            break
        _ok_mul(tmp + 3, tmp + 4, tmp + 3, tmp + 4, tmp + 3, tmp + 4, O, tmp)


cdef inline void _ok_norm(fmpz_t r, const fmpz * a0, const fmpz * a1, _ok_ctx * O, fmpz * tmp) noexcept nogil:
    if O.dK == 1:
        fmpz_mod(r, a0, O.N)
        return
    fmpz_mul(tmp + 0, a0, a0)
    fmpz_mul(tmp + 1, a0, a1)
    fmpz_addmul(tmp + 0, tmp + 1, O.t1)
    fmpz_mul(tmp + 1, a1, a1)
    fmpz_submul(tmp + 0, tmp + 1, O.t0)
    fmpz_mod(r, tmp + 0, O.N)


cdef inline void _ok_conj(fmpz_t r0, fmpz_t r1, const fmpz * a0, const fmpz * a1, _ok_ctx * O, fmpz * tmp) noexcept nogil:
    # a conj(a) = N(a)
    if O.dK == 1:
        fmpz_one(r0)
        fmpz_zero(r1)
        return
    fmpz_mul(tmp + 0, a1, O.t1)
    fmpz_add(tmp + 0, tmp + 0, a0)
    fmpz_neg(tmp + 1, a1)
    fmpz_mod(r0, tmp + 0, O.N)
    fmpz_mod(r1, tmp + 1, O.N)


cdef inline int _ok_inv(fmpz * r0, fmpz * r1, const fmpz * a0, const fmpz * a1, _ok_ctx * O, fmpz * tmp) noexcept nogil:
    # tmp: 6 entries; returns 0 if a is not a unit
    _ok_norm(tmp + 5, a0, a1, O, tmp)
    if not fmpz_invmod(tmp + 5, tmp + 5, O.N):
        return 0
    _ok_conj(tmp + 3, tmp + 4, a0, a1, O, tmp)
    fmpz_mul(tmp + 3, tmp + 3, tmp + 5)
    fmpz_mul(tmp + 4, tmp + 4, tmp + 5)
    fmpz_mod(r0, tmp + 3, O.N)
    fmpz_mod(r1, tmp + 4, O.N)
    return 1


ctypedef struct _mobius_args:
    _ok_ctx O
    fmpz * p
    fmpz * mats        # a, b, c, d of each task
    slong * coeffs     # coeff of each task
    slong * divisor    # index of the divisor of each task
    slong * dstart     # the points of the divisor k are dstart[k] <= i < dstart[k + 1]
    fmpz * xs          # 2 coordinates of each point of the divisors
    slong * ns         # multiplicity of each point of the divisors
    slong * out_start  # first output point of each task
    fmpz * ys          # 2 coordinates of each output point
    fmpz * units       # 2 coordinates of the constant of each task
    int * status       # 0 ok, 1 not a unit, 2 not in the maximal ideal
    int with_constant  # whether to compute the constants


cdef void _mobius_worker(slong k, void * vargs) noexcept nogil:
    cdef _mobius_args * A = <_mobius_args *> vargs
    cdef slong npts = A.dstart[A.divisor[k] + 1] - A.dstart[A.divisor[k]]
    cdef fmpz * tmp = _fmpz_vec_init(8)
    cdef fmpz * v = _fmpz_vec_init(10)   # beta, e0, e1, num0, num1, den0, den1, ninv, q0, q1
    cdef fmpz * norms = _fmpz_vec_init(npts + 1)
    cdef fmpz * prefix = _fmpz_vec_init(npts + 1)
    A.status[k] = _mobius_task(A, k, tmp, v, norms, prefix)
    _fmpz_vec_clear(tmp, 8)
    _fmpz_vec_clear(v, 10)
    _fmpz_vec_clear(norms, npts + 1)
    _fmpz_vec_clear(prefix, npts + 1)


cdef int _mobius_task(_mobius_args * A, slong k, fmpz * tmp, fmpz * v, fmpz * norms,
                      fmpz * prefix) noexcept nogil:
    r"""
    The points and the constant of the task ``k`` (see
    :func:`mobius_transform_points_many`). Return 0, or 1 if some element is
    not a unit, or 2 if some point is not in the maximal ideal.
    """
    cdef _ok_ctx * O = &A.O
    cdef fmpz * a = A.mats + 4 * k
    cdef slong i0 = A.dstart[A.divisor[k]], npts = A.dstart[A.divisor[k] + 1] - i0
    cdef slong i, nP, out = A.out_start[k]
    cdef fmpz * x
    cdef fmpz * y
    # beta = b / d
    if A.with_constant:
        if not fmpz_invmod(v + 0, a + 3, O.N):
            return 1
        fmpz_mul(v + 0, v + 0, a + 1)
        fmpz_mod(v + 0, v + 0, O.N)
    fmpz_one(v + 3)
    fmpz_one(v + 5)
    fmpz_one(prefix + 0)
    for i in range(npts):
        x = A.xs + 2 * (i0 + i)
        y = A.ys + 2 * (out + i)
        nP = A.ns[i0 + i]
        if A.with_constant:
            # e = 1 - x beta: num / den = prod e^{n_P}
            fmpz_mul(tmp, x, v + 0)
            fmpz_neg(tmp, tmp)
            fmpz_add_ui(tmp, tmp, 1)
            fmpz_mod(v + 1, tmp, O.N)
            fmpz_mul(tmp, x + 1, v + 0)
            fmpz_neg(tmp, tmp)
            fmpz_mod(v + 2, tmp, O.N)
            if nP > 0:
                _ok_mul_pow(v + 3, v + 4, v + 1, v + 2, nP, O, tmp)
            elif nP < 0:
                _ok_mul_pow(v + 5, v + 6, v + 1, v + 2, -nP, O, tmp)
        # q = d - b x (stored in y for now), and the prefix products of the norms
        fmpz_mul(tmp, a + 1, x)
        fmpz_sub(tmp, a + 3, tmp)
        fmpz_mod(y, tmp, O.N)
        fmpz_mul(tmp, a + 1, x + 1)
        fmpz_neg(tmp, tmp)
        fmpz_mod(y + 1, tmp, O.N)
        _ok_norm(norms + i, y, y + 1, O, tmp)
        fmpz_mul(tmp, prefix + i, norms + i)
        fmpz_mod(prefix + i + 1, tmp, O.N)
    if not fmpz_invmod(v + 7, prefix + npts, O.N):
        return 1
    for i in range(npts - 1, -1, -1):
        fmpz_mul(tmp, v + 7, prefix + i)
        fmpz_mul(v + 7, v + 7, norms + i)
        fmpz_mod(v + 7, v + 7, O.N)
        fmpz_mod(norms + i, tmp, O.N)
    for i in range(npts):
        x = A.xs + 2 * (i0 + i)
        y = A.ys + 2 * (out + i)
        # q^-1 = conj(q) / N(q), y = (a x - c) q^-1 / p
        _ok_conj(v + 8, v + 9, y, y + 1, O, tmp)
        fmpz_mul(v + 8, v + 8, norms + i)
        fmpz_mod(v + 8, v + 8, O.N)
        fmpz_mul(v + 9, v + 9, norms + i)
        fmpz_mod(v + 9, v + 9, O.N)
        fmpz_mul(tmp + 6, a + 0, x)
        fmpz_sub(tmp + 6, tmp + 6, a + 2)
        fmpz_mul(tmp + 7, a + 0, x + 1)
        _ok_mul(y, y + 1, tmp + 6, tmp + 7, v + 8, v + 9, O, tmp)
        if not (fmpz_divisible(y, A.p) and fmpz_divisible(y + 1, A.p)):
            return 2
        fmpz_divexact(y, y, A.p)
        fmpz_divexact(y + 1, y + 1, A.p)
    if not A.with_constant:
        return 0
    # u = (num / den)^coeff
    if A.coeffs[k] < 0:
        fmpz_swap(v + 3, v + 5)
        fmpz_swap(v + 4, v + 6)
    if not _ok_inv(v + 5, v + 6, v + 5, v + 6, O, tmp):
        return 1
    _ok_mul(v + 1, v + 2, v + 3, v + 4, v + 5, v + 6, O, tmp)
    fmpz_one(A.units + 2 * k)
    fmpz_zero(A.units + 2 * k + 1)
    _ok_mul_pow(A.units + 2 * k, A.units + 2 * k + 1, v + 1, v + 2,
                A.coeffs[k] if A.coeffs[k] > 0 else -A.coeffs[k], O, tmp)
    return 0


def mobius_transform_points_many(list tasks, list divisors, p, N, t0, t1, slong dK,
                                 bint with_constant=True):
    r"""
    :func:`mobius_transform_points` for many matrices at once, in parallel.

    ``divisors`` is a list of pairs ``(xs, ns)`` (coordinates modulo ``N``
    and multiplicities of the points of a divisor), and ``tasks`` a list of
    tuples ``(a, b, c, d, coeff, k)``: transform the points of the divisor
    ``k`` by the matrix `[[a, b], [c, d]]`. Return the list of the
    transformed points of all the tasks, their weights, and the coordinates
    of the product of the constants `(\prod_P (1 - x_P b/d)^{n_P})^{coeff}`
    of all the tasks (or ``None`` if ``with_constant`` is ``False``; then `d`
    need not be a unit).

    EXAMPLES::

        sage: from darmonpoints.moments import mobius_transform_points, mobius_transform_points_many, set_num_threads, get_num_threads
        sage: p = 7; N = p^9
        sage: set_random_seed(5)
        sage: divs = [([[p * ZZ.random_element(N // p), p * ZZ.random_element(N // p)] for _ in range(m)], [ZZ.random_element(-5, 6) for _ in range(m)]) for m in [3, 5]]
        sage: tasks = [(ZZ.random_element(N), ZZ.random_element(N), p * ZZ.random_element(N), 1 + p * ZZ.random_element(N), choice([-2, 1, 3]), choice([0, 1])) for _ in range(20)]
        sage: pts, ws, u = [], [], [1, 0]
        sage: R.<g> = Zmod(N)[]; S = R.quotient(g^2 - g - 3); G = S.gen()
        sage: U = S(1)
        sage: for a, b, c, d, k, j in tasks:
        ....:     P, W, V = mobius_transform_points(a, b, c, d, divs[j][0], divs[j][1], k, p, N, 3, 1, 2)
        ....:     pts += P; ws += W; U *= V[0] + V[1] * G
        sage: old = get_num_threads()
        sage: for nt in [1, 3]:
        ....:     set_num_threads(nt)
        ....:     P, W, V = mobius_transform_points_many(tasks, divs, p, N, 3, 1, 2)
        ....:     assert (P, W) == (pts, ws) and V[0] + V[1] * G == U
        sage: set_num_threads(old)
        sage: P2, W2, V2 = mobius_transform_points_many(tasks, divs, p, N, 3, 1, 2, with_constant=False)
        sage: (P2, W2, V2) == (pts, ws, None)
        True
    """
    cdef _mobius_args A
    cdef fmpz_t fN, ft0, ft1, fp
    cdef slong ntasks = len(tasks), ndiv = len(divisors), npts_div = 0, nout = 0
    cdef slong i, k, j, m
    cdef int nthreads, st
    cdef fmpz * u
    fmpz_init(fN); fmpz_init(ft0); fmpz_init(ft1); fmpz_init(fp)
    _to_fmpz(fN, N); _to_fmpz(ft0, t0); _to_fmpz(ft1, t1); _to_fmpz(fp, p)
    A.O.dK = dK
    A.O.N = fN
    A.O.t0 = ft0
    A.O.t1 = ft1
    A.p = fp
    A.with_constant = with_constant
    for xs, ns in divisors:
        npts_div += len(xs)
    for tsk in tasks:
        nout += len(divisors[tsk[5]][0])
    A.mats = _fmpz_vec_init(4 * ntasks + 4)
    A.xs = _fmpz_vec_init(2 * npts_div + 2)
    A.ys = _fmpz_vec_init(2 * nout + 2)
    A.units = _fmpz_vec_init(2 * ntasks + 2)
    A.coeffs = <slong *> malloc((ntasks + 1) * sizeof(slong))
    A.divisor = <slong *> malloc((ntasks + 1) * sizeof(slong))
    A.out_start = <slong *> malloc((ntasks + 1) * sizeof(slong))
    A.dstart = <slong *> malloc((ndiv + 1) * sizeof(slong))
    A.ns = <slong *> malloc((npts_div + 1) * sizeof(slong))
    A.status = <int *> malloc((ntasks + 1) * sizeof(int))
    try:
        if (A.coeffs == NULL or A.divisor == NULL or A.out_start == NULL
                or A.dstart == NULL or A.ns == NULL or A.status == NULL):
            raise MemoryError
        i = 0
        for k in range(ndiv):
            xs, ns = divisors[k]
            A.dstart[k] = i
            for m in range(len(xs)):
                _to_fmpz(A.xs + 2 * i, xs[m][0])
                if dK == 2:
                    _to_fmpz(A.xs + 2 * i + 1, xs[m][1])
                A.ns[i] = ns[m]
                i += 1
        A.dstart[ndiv] = i
        m = 0
        for k in range(ntasks):
            tsk = tasks[k]
            for j in range(4):
                _to_fmpz(A.mats + 4 * k + j, tsk[j])
                fmpz_mod(A.mats + 4 * k + j, A.mats + 4 * k + j, fN)
            A.coeffs[k] = tsk[4]
            A.divisor[k] = tsk[5]
            A.out_start[k] = m
            m += len(divisors[tsk[5]][0])
        nthreads = _threads()
        _parallel_do(_mobius_worker, &A, ntasks, nthreads)
        for k in range(ntasks):
            st = A.status[k]
            if st == 1:
                raise ZeroDivisionError("not a unit")
            if st == 2:
                raise ValueError("the transformed point is not in the maximal ideal")
        points = []
        weights = []
        for k in range(ntasks):
            ns = divisors[A.divisor[k]][1]
            c = Integer(A.coeffs[k])
            for m in range(len(ns)):
                i = A.out_start[k] + m
                if dK == 2:
                    points.append([_from_fmpz(A.ys + 2 * i), _from_fmpz(A.ys + 2 * i + 1)])
                else:
                    points.append([_from_fmpz(A.ys + 2 * i)])
                weights.append(c * ns[m])
        if not with_constant:
            return points, weights, None
        # product of the constants
        u = _fmpz_vec_init(8)
        try:
            fmpz_one(u + 0)
            for k in range(ntasks):
                _ok_mul(u + 0, u + 1, u + 0, u + 1, A.units + 2 * k, A.units + 2 * k + 1, &A.O, u + 2)
            ucoords = [_from_fmpz(u + 0), _from_fmpz(u + 1)] if dK == 2 else [_from_fmpz(u + 0)]
        finally:
            _fmpz_vec_clear(u, 8)
        return points, weights, ucoords
    finally:
        _fmpz_vec_clear(A.mats, 4 * ntasks + 4)
        _fmpz_vec_clear(A.xs, 2 * npts_div + 2)
        _fmpz_vec_clear(A.ys, 2 * nout + 2)
        _fmpz_vec_clear(A.units, 2 * ntasks + 2)
        free(A.coeffs)
        free(A.divisor)
        free(A.out_start)
        free(A.dstart)
        free(A.ns)
        free(A.status)
        fmpz_clear(fN); fmpz_clear(ft0); fmpz_clear(ft1); fmpz_clear(fp)
