import warnings
from itertools import product

from sage.arith.misc import fundamental_discriminant
from sage.geometry.hyperbolic_space.hyperbolic_interface import HyperbolicPlane
from sage.modular.pollack_stevens.manin_map import *

from darmonpoints.arithgroup import angle_sign, intersect_geodesic_arcs
from darmonpoints.cohomology_arithmetic import (
    ArithAction,
    CohArbitrary,
    lift_guard_digits,
)
from darmonpoints.homology import *

# from darmonpoints.ocmodule import AddMeromorphicFunctions
from darmonpoints.meromorphic import MeromorphicFunctions
from darmonpoints.sarithgroup import *
from darmonpoints.util import *
from darmonpoints.util import _ProgressBar

# distinguished_open = "OCp"  # Needed if we want to compare with Darmon points!
distinguished_open = "Uinf"


def _word_terms(G, word):
    r"""
    The list of triples ``(i, h, sign)`` such that the value of a
    (multiplicative) cocycle `c` at the element of ``G`` with Tietze word
    ``word`` is the product of the `(h \cdot c(\gamma_i))^{sign}`
    (``h = None`` meaning no action), with the same group elements as in
    ``_evaluate_word_tietze_naive``.
    """
    terms = []
    if len(word) > 0:
        a = word[0]
        if a > 0:
            terms.append((a - 1, None, 1))
            h = G.gen(a - 1)
        else:
            a0 = -a - 1
            h = G.gen(a0) ** -1
            terms.append((a0, h, -1))
        for a in word[1:]:
            if a > 0:
                terms.append((a - 1, h, 1))
                h = h * G.gen(a - 1)
            else:
                a0 = -a - 1
                h = h * G.gen(a0) ** -1
                terms.append((a0, h, -1))
    return terms


class OverconvergentDVCocycle(SageObject):
    def __init__(self, G, phi0, base_ring=None):
        self.G = G
        self.phi0 = phi0
        HDiv = phi0.parent()
        Div = HDiv.coefficient_module()
        if base_ring is None:
            K = Div.base_ring()
        else:
            K = base_ring
        self.K = K
        prec = K.precision_cap()
        wp = G.embed(G.wp(), prec)
        act = lambda g, v: g.matrix().change_ring(K) * v

        if distinguished_open == "Uinf":
            Mer = MeromorphicFunctions(K, G.p, prec)
        else:
            Mer = MeromorphicFunctions(
                K, G.p, prec, twisting_matrix=Matrix(ZZ, 2, 2, [0, 1, G.prime(), 0])
            )  # DEBUG: used to be wp
        self.HpMer = CohArbitrary(G.small_group(), Mer, action_map=act)
        Gpgens = G.small_group().gens()
        phi = self.HpMer([phi0.evaluate(G.Gpn(g.quaternion_rep)) for g in Gpgens])
        phi_tw = self.HpMer(
            [
                phi0.evaluate(
                    G.Gpn(G.wp() ** -1 * g.quaternion_rep * G.wp())
                ).left_act_by_matrix(wp)
                for g in Gpgens
            ]
        )
        if distinguished_open == "Uinf":
            self.phi1 = phi_tw
            self.phi2 = phi
        else:
            self.phi1 = phi
            self.phi2 = phi_tw

    def base_ring(self):
        return self.K

    def _str_(self):
        return "Overconvergent DV cocycle for group %s" % self.G

    def improve(self, prec):
        G = self.G
        p = G.prime()
        GGp = G.small_group()
        if distinguished_open == "Uinf":
            Up_reps = tuple([G.wp() ** -1 * o * G.wp() for o in G.get_Up_reps()])
        else:
            Up_reps = tuple(G.get_Up_reps())
        Up_data = GGp.get_hecke_data(p, hecke_reps=Up_reps)
        try:
            self._improve_log(prec, Up_reps, Up_data)
            return
        except (
            ValueError,
            TypeError,
            NotImplementedError,
            ZeroDivisionError,
            ImportError,
        ) as e:
            verbose("Not using logarithms to iterate Up (%s)" % e)
        try:
            self._improve_integer(prec, Up_reps, Up_data)
            return
        except (ValueError, NotImplementedError) as e:
            verbose("Using p-adic arithmetic to iterate Up (%s)" % e)
        tmp = self.HpMer(self.phi1)
        phi_list = [self.HpMer(0), self.HpMer(self.phi1)]
        val = -1
        for i in range(prec):
            update_progress(
                float(val + 1) / prec, "Iterating Up (%s/%s)" % (val + 1, prec)
            )
            tmp = self.HpMer.apply_hecke_operator(
                tmp, p, hecke_data=Up_data, hecke_reps=Up_reps, as_Up=True
            )
            phi_list[i % 2] += tmp
            val = min([o.valuation() for o in tmp.values()])
            if val >= prec:
                break
        self.phi_even, self.phi_odd = phi_list
        return

    def _improve_log(self, prec, Up_reps, Up_data):
        r"""
        Same as :meth:`improve`, computing with the logarithms of the series.

        The values of the cocycle are principal units `f` (`f(0) = 1`) whose
        coefficient of degree `m` is divisible by `p^m`. Their logarithms add
        up when the series are multiplied, and the action of the group (with
        the normalization `f(0) = 1`, which becomes `\log f(0) = 0`) is
        linear on them: `U_p` becomes a linear map, whose matrix is built once
        with the moment matrices of the products `g h` of `2 \times 2`
        matrices (see
        :meth:`darmonpoints.cohomology_arithmetic.ArithCohOverconvergent._Up_local_matrix_filtration`,
        here acting on coefficients instead of moments). Then the iteration
        only involves matrix-vector products, which get cheaper as the terms
        gain `p`-adic digits, and the exponential is taken at the end.

        The coefficients are scaled: `L' = p^c \log f`, with `p^c` larger than
        the length `n` of the series, has its coefficient of degree `m`
        divisible by `p^m`, and is stored as the integer coordinates of
        `L'_m / p^m`, modulo `p^{n - m}`.

        Raise ``ValueError`` (before changing anything) if some hypothesis
        does not hold, so that :meth:`improve` falls back to the multiplicative
        iteration.
        """
        from darmonpoints.cohomology_arithmetic import _accumulate_products
        from darmonpoints.meromorphic import MeromorphicIntegerArithmetic
        from darmonpoints.moments import (
            divexact_inplace,
            filtration_valuation,
            filtration_weighted_valuation,
            reduce_scaled_matrix,
            scaled_matvec,
        )

        G = self.G
        GGp = G.small_group()
        HpMer = self.HpMer
        Mer = HpMer.coefficient_module()
        K = Mer.base_ring()
        I = MeromorphicIntegerArithmetic(Mer)  # NotImplementedError if not unramified
        O = I._O
        dK = I.d
        p = ZZ(K.prime())
        n = ZZ(Mer._prec)
        N = p**n
        c = 0
        while p**c <= n:
            c += 1
        phi1 = HpMer(self.phi1)
        one_param = Matrix(K, 2, 2, [1, 0, 0, 1])
        if any(v._parameter != one_param for v in phi1.values()):
            raise NotImplementedError("Only implemented for the trivial parameter")
        gens = GGp.gens()
        ng = len(gens)
        Ps = Mer.power_series_ring()

        # Scaled logarithms of the values of phi1
        def scaled_log(f):
            F = Ps(list(f._value))
            if F[0] != 1 or any(
                F[m] != 0 and F[m].valuation() < m for m in range(1, n)
            ):
                raise ValueError("The values are not principal units of the right kind")
            L = (F.derivative() / F).integral()
            cols = [[] for _ in range(dK)]
            for m in range(n):
                x = p**c * K(L[m]) if m > 0 else K(0)
                coords = I._coords(x.add_bigoh(n))
                for r in range(dK):
                    if coords[r] % p**m != 0:
                        raise ValueError("Unexpected valuation of the logarithm")
                    cols[r].append(coords[r] // p**m % p ** (n - m))
            return cols

        logs = [scaled_log(f) for f in phi1.values()]
        T = [matrix(ZZ, ng * n, 1, [x for L in logs for x in L[r]]) for r in range(dK)]

        # The matrix of U_p on the scaled coefficients, built transposed: the
        # rows of the block (i, j) are indexed by the coefficients of the input
        # (value at gamma_i) and the columns by those of the output (gamma_j).
        terms = self._Up_terms(Up_reps, Up_data)
        contributions = {}
        for j, row in enumerate(terms):
            for lst, g in row:
                for i, h, sign in lst:
                    key = g if h is None else g * h
                    targets = contributions.setdefault(key, {})
                    targets[i, j] = targets.get((i, j), 0) + sign
        products = []
        for x, targets in contributions.items():
            targets = [(i * n, j * n, c) for (i, j), c in targets.items() if c != 0]
            if targets:
                abcd = tuple(
                    ZZ(o.lift() if hasattr(o, "lift") else o) % N
                    for o in G.embed(x.quaternion_rep, n).adjugate().list()
                )
                products.append(abcd + (targets,))
        Ut = matrix(ZZ, ng * n, ng * n)
        _accumulate_products(Ut, products, p, n, n, True, True)
        U = Ut.transpose()
        del Ut
        reduce_scaled_matrix(U, p, n, n)
        for j in range(ng):
            U.set_row_to_multiple_of_row(j * n, j * n, 0)  # f(0) = 1

        # Iterate on the logarithms
        acc = [
            [matrix(ZZ, ng * n, 1) for _ in range(dK)],
            [t.__copy__() for t in T],
        ]
        reduced_to = n
        for it in range(prec):
            update_progress(float(it) / prec, "Iterating Up (%s/%s)" % (it, prec))
            v = min(filtration_valuation(t, p, n, n) for t in T)
            if v >= n:
                break
            if 8 * (reduced_to - (n - v)) >= n:
                reduce_scaled_matrix(U, p, n - v, n)
                reduced_to = n - v
            newT = []
            for t in T:
                if v > 0:
                    divexact_inplace(t, p**v)
                w = scaled_matvec(U, t, p, n - v, n)
                if v > 0:
                    w = p**v * w
                newT.append(w)
            T = newT
            for r in range(dK):
                acc[it % 2][r] += T[r]
            val = min(filtration_weighted_valuation(t, p, n, n) for t in T) - c
            if val >= prec:
                break
        update_progress(1.0, "Iterating Up (%s/%s)" % (prec, prec))

        # Back to the series: f = exp(L), with f' = L' f
        inv = [None] + [K(1) / k for k in range(1, n)]

        def to_series(cols, gi):
            L = [K(0)]
            for m in range(1, n):
                coords = [p**m * ZZ(cols[r][gi * n + m, 0]) for r in range(dK)]
                L.append(O.element([x % N for x in coords], n) / p**c)
            dL = [m * L[m] for m in range(n)]
            f = [K(1)]
            for m in range(1, n):
                f.append(inv[m] * sum(dL[k] * f[m - k] for k in range(1, m + 1)))
            return Mer([o.add_bigoh(n) for o in f], check=False)

        self.phi_even, self.phi_odd = [
            HpMer([to_series(cols, gi) for gi in range(ng)]) for cols in acc
        ]
        # The scaled logarithms, for _evaluate_at_cycle_log
        self._log_data = dict(acc=acc, n=n, c=c, ng=ng, dK=dK, I=I, N=N, p=p)
        return

    def _Up_terms(self, Up_reps, Up_data):
        r"""
        The data of the action of `U_p`, as computed by
        ``CohArbitrary.apply_hecke_operator`` (with the naive evaluation of
        cocycles): for each generator `\gamma_j` and each representative `g`,
        the pair ``(terms, g)``, where ``terms`` is the list of triples
        ``(i, h, sign)`` such that the value of `U_p c` at `\gamma_j` is the
        product over `g` of `g` acting on the product of the
        `(h \cdot c(\gamma_i))^{sign}` (``h = None`` meaning no action).
        """
        GGp = self.G.small_group()
        ans = []
        for gamma in GGp.gens():
            row = []
            for g in Up_reps:
                x = Up_data[(g, gamma.quaternion_rep)]
                if x.parent() is not GGp:
                    x = GGp(x)
                row.append((_word_terms(GGp, x.word_rep), GGp(g)))
            ans.append(row)
        return ans

    def _improve_integer(self, prec, Up_reps, Up_data):
        r"""
        Same as :meth:`improve`, but computing with the integer coordinates of
        the series modulo `p^N` (see
        :class:`darmonpoints.meromorphic.MeromorphicIntegerArithmetic`). The
        result is the same, since the `p`-adic computation is done with
        absolute precision `N` anyway.

        Raise ``ValueError`` or ``NotImplementedError`` (before changing
        anything) if this is not possible.
        """
        from darmonpoints.meromorphic import MeromorphicIntegerArithmetic

        HpMer = self.HpMer
        Mer = HpMer.coefficient_module()
        I = MeromorphicIntegerArithmetic(Mer)
        phi1 = HpMer(self.phi1)
        one_param = Matrix(Mer.base_ring(), 2, 2, [1, 0, 0, 1])
        if any(v._parameter != one_param for v in phi1.values()):
            raise NotImplementedError("Only implemented for the trivial parameter")
        terms = self._Up_terms(Up_reps, Up_data)
        # Integer matrices of the actions
        mats = {}

        def action(h):
            try:
                return mats[h]
            except KeyError:
                B = mats[h] = I.action_matrix(
                    Mer.get_action_data(h, one_param, one_param)
                )
                return B

        for row in terms:
            for lst, g in row:
                action(g)
                for _, h, _ in lst:
                    if h is not None:
                        action(h)

        def apply_Up(c):
            ans = []
            for row in terms:
                res = None
                for lst, g in row:
                    if len(lst) == 0:
                        continue  # the value at the empty word is 1
                    num = None
                    den = None
                    for i, h, sign in lst:
                        v = c[i] if h is None else I.act(c[i], mats[h])
                        if sign > 0:
                            num = v if num is None else I.mul(num, v)
                        else:
                            den = v if den is None else I.mul(den, v)
                    W = I.inverse(den) if num is None else num
                    if num is not None and den is not None:
                        W = I.mul(W, I.inverse(den))
                    W = I.act(W, mats[g])
                    res = W if res is None else I.mul(res, W)
                ans.append(I.one if res is None else I.normalize(res))
            return ans

        tmp = [I.from_element(v) for v in phi1.values()]
        phi_list = [[I.one for _ in tmp], list(tmp)]
        val = -1
        for i in range(prec):
            update_progress(
                float(val + 1) / prec, "Iterating Up (%s/%s)" % (val + 1, prec)
            )
            tmp = apply_Up(tmp)
            phi_list[i % 2] = [I.mul(a, b) for a, b in zip(phi_list[i % 2], tmp)]
            val = min([I.valuation(o) for o in tmp])
            if val >= prec:
                break
        self.phi_even, self.phi_odd = [
            HpMer([I.to_element(o) for o in lst]) for lst in phi_list
        ]
        return

    def _evaluate_at_cycle_log(self, theta):
        r"""
        Same as :meth:`_evaluate_at_cycle`, with the logarithms of the values
        of the cocycles (computed by :meth:`_improve_log`).

        The value of a cocycle at `g` is a product of the `h \cdot c(\gamma_i)`
        and their inverses (see :func:`_word_terms`), where `h` acts on a
        series `f` by `f(h^{-1} z) / f(h^{-1} 0)`. Since the divisors of the
        cycle have degree zero, the constants cancel, and

        .. MATH::

            \log \prod_{(g, D)} c(g)(D) = \sum_{(g, D)} \sum_{(i, h, s)} s
            \sum_P n_P L_i(h^{-1} P),

        where `L_i = \log c(\gamma_i) = \sum_m p^{m - c} x_{i,m} z^m`. This is
        the pairing of the `x_{i,m}` with the power sums of the points
        `p h^{-1} P`, which are computed (in parallel) with
        :func:`darmonpoints.moments.mobius_transform_points_many` and
        :func:`darmonpoints.moments.power_sums_many`. The values are
        principal units, recovered with the exponential.

        The points of the cycle may be known to less than the precision `n`
        of the logarithms (the construction of a cycle can lose a few
        digits); let `n' < n` be the smallest absolute precision of the
        points. The points are then lifted to precision `n` and the values
        returned with precision `\min(n - c, n' + 1)` instead of `n - c`.
        An error `\epsilon` in `P` changes `z = p h^{-1} P` by
        `p \epsilon / ((\gamma P + \delta)(\gamma (P + \epsilon) + \delta))`,
        where `(\gamma, \delta)` is the second row of the matrix of
        `h^{-1}`; its entries are integral and `\gamma P + \delta` is a unit
        (or the computation raises), so this has valuation at least
        `v(\epsilon) + 1`. As a series in `z`, each value `F` of the cocycle
        has integral coefficients and `F(0) = 1`, so `F(z + \Delta z) / F(z)`
        lies in `1 + \Delta z \cdot O` and its logarithm has valuation at
        least `n' + 1`: the points cost nothing beyond the `n - c` digits of
        the computation itself as long as `n' \geq n - c - 1`.

        Raise ``AttributeError`` if the logarithms are not available, and
        ``ValueError`` (or ``ZeroDivisionError``) if some point is not of the
        expected form.
        """
        from darmonpoints.integrals import _weight_classes
        from darmonpoints.moments import mobius_transform_points_many, power_sums_many

        data = self._log_data
        acc, n, c, ng, dK, I, N, p = (
            data[k] for k in ("acc", "n", "c", "ng", "dK", "I", "N", "p")
        )
        if p == 2:
            raise NotImplementedError("p = 2")
        K = self.K
        G = self.G
        GGp = G.small_group()
        if dK == 2:
            st = {(r, s, l): v for r, s, l, v in I._structure}
            t0, t1 = ZZ(st.get((1, 1, 0), 0)), ZZ(st.get((1, 1, 1), 0))
        else:
            t0, t1 = ZZ(0), ZZ(0)
        # The precision of the points
        npts = n
        for g, D in theta:
            for P, _ in D:
                npts = min(npts, K(P).precision_absolute())
        if npts < 0:
            raise ValueError("Not enough precision")
        divisors = []
        tasks = [[] for _ in range(ng)]
        mats = {}
        for g, D in theta:
            pts = list(D)
            ns = [ZZ(m) for _, m in pts]
            if sum(ns) != 0:
                raise ValueError("The divisors of the cycle must have degree zero")
            if npts < n:
                xs = [I._coords(K(P).lift_to_precision(n)) for P, _ in pts]
            else:
                xs = [I._coords(K(P)) for P, _ in pts]
            kdiv = len(divisors)
            divisors.append((xs, ns))
            x = g if g.parent() is GGp else GGp(g)
            for i, h, sign in _word_terms(GGp, x.word_rep):
                if h is None:
                    a, b, cc, d = 1, 0, 0, 1
                else:
                    key = h.quaternion_rep
                    try:
                        a, b, cc, d = mats[key]
                    except (KeyError, TypeError):
                        a, b, cc, d = (
                            ZZ(o.lift() if hasattr(o, "lift") else o) % N
                            for o in G.embed(key, n).adjugate().list()
                        )
                        try:
                            mats[key] = (a, b, cc, d)
                        except TypeError:
                            pass
                # z = p (a P + b) / (c P + d) = (A P - C) / (D - B P) / p
                tasks[i].append((p**2 * a, -cc, -(p**2) * b, d, ZZ(sign), kdiv))
        problems = []
        for i in range(ng):
            pts, ws, _ = mobius_transform_points_many(
                tasks[i], divisors, p, N, t0, t1, dK, with_constant=False
            )
            problems.append(_weight_classes(pts, ws))
        sums = power_sums_many(problems, n, N, t0, t1, dK)
        O = I._O
        ans = []
        for cols in acc:
            tot = [ZZ(0)] * dK
            for i in range(ng):
                S = sums[i]
                for m in range(1, n):
                    xm = [ZZ(cols[r][i * n + m, 0]) for r in range(dK)]
                    sm = [S[r][m] for r in range(dK)]
                    if dK == 1:
                        tot[0] += xm[0] * sm[0]
                    else:
                        w = xm[1] * sm[1]
                        tot[0] += xm[0] * sm[0] + t0 * w
                        tot[1] += xm[0] * sm[1] + xm[1] * sm[0] + t1 * w
            logJ = O.element([o % N for o in tot], n) / p**c
            if npts < n:
                logJ = logJ.add_bigoh(npts + 1)  # precision min(n - c, npts + 1)
            ans.append(logJ.exp())
        return tuple(ans)

    def evaluate_at_cycle(self, theta, parity):
        ans_even, ans_odd = self._evaluate_at_cycle(theta)
        if parity == "even":
            return ans_even
        elif parity == "odd":
            return ans_odd
        elif parity == "+":
            return ans_even / ans_odd
        elif parity == "-":
            return ans_even * ans_odd

    def _evaluate_at_cycle(self, theta):
        try:
            return self._evaluate_at_cycle_log(theta)
        except (ValueError, ZeroDivisionError) as e:
            # The logarithms are available, but not usable on this cycle:
            # the evaluation word by word is much slower, say so.
            warnings.warn(
                "Not using logarithms to evaluate at the cycle (%s); "
                "evaluating word by word, which is much slower" % e
            )
        except (AttributeError, TypeError, NotImplementedError) as e:
            verbose("Not using logarithms to evaluate at the cycle (%s)" % e)
        p = self.G.prime()
        ans_odd = 1
        ans_even = 1
        for g, D in theta:
            ans_odd *= self.phi_odd.evaluate(g).evaluate(D)
            ans_even *= self.phi_even.evaluate(g).evaluate(D)
        return ans_even, ans_odd


def construct_conjectural_field(
    D1,
    D2,
    magma,
    extra_conductor_1=1,
    extra_conductor_2=1,
    base=None,
    return_units=True,
):
    if base is None:
        try:
            _ = QQ(D1)
            _ = QQ(D2)
            base = QQ
        except TypeError:
            base = D1.parent()
    if base == QQ:
        # The conductor of a non-fundamental discriminant D = d_K f^2: the ray class
        # field modulo f contains the narrow ring class field of conductor f
        extra_conductor_1 *= discriminant_conductor(D1)[1]
        extra_conductor_2 *= discriminant_conductor(D2)[1]
    R = PolynomialRing(QQ, "x")
    x = R.gen()
    F1 = (
        base.extension(x**2 - D1, names="aaa")
        if base != QQ
        else QuadraticField(D1, names="aaa")
    )
    F2 = (
        base.extension(x**2 - D2, names="bbb")
        if base != QQ
        else QuadraticField(D2, names="aaa")
    )
    F1 = F1.absolute_field(names="aaa")
    F2 = F2.absolute_field(names="bbb")

    H1 = NumberField(ray_class_field_polynomial(F1, extra_conductor_1), names="a")
    a = H1.gen()

    H2 = NumberField(ray_class_field_polynomial(F2, extra_conductor_2), names="b")
    b = H2.gen()
    M = NumberField(
        sage_eval(
            str(gp.polredabs(H1.composite_fields(H2)[0].polynomial())), locals={"x": x}
        ),
        names="z",
    )
    phi1, phi2 = F1.embeddings(M)[0], F2.embeddings(M)[0]
    if return_units:
        return M, list(
            set([phi1(o) for o in F1.units()] + [phi2(o) for o in F2.units()])
        )
    else:
        return M


# If ringclassfield = False, only construct the compositum of the quadratic fields
def construct_bigfield(Dlist, magma, base=None, ringclassfield=True):
    if base is None:
        base = QQ
    R = PolynomialRing(QQ, "x")
    x = R.gen()
    Hlist = []
    for D in Dlist:
        F1 = base.extension(x**2 - D, names="a") if base != QQ else QuadraticField(D)
        F1 = F1.absolute_field(names="a")
        if ringclassfield:
            H1 = NumberField(ray_class_field_polynomial(F1, 1), names="a")
            a = H1.gen()
        else:
            H1 = F1
        Hlist.append(H1)

    H = Hlist[0]
    for H2 in Hlist[1:]:
        H = NumberField(
            sage_eval(
                str(gp.polredabs(H.composite_fields(H2)[0].polynomial())),
                locals={"x": x},
            ),
            names="z",
        )
    return H


def darmon_vonk_overconvergent_cocycle(
    G, D, prec, lift=True, working_prec=None, extra_conductor=1, outfile=None, **kwargs
):
    fwrite("# Initializing cocycle...", outfile)
    phi0 = darmon_vonk_cocycle(
        G, D, prec, extra_conductor=extra_conductor, outfile=outfile, **kwargs
    )
    Phi = OverconvergentDVCocycle(G, phi0)
    if lift:
        fwrite("# Lifting cocycle...", outfile)
        Phi.improve(prec)
    return Phi


def darmon_vonk_group(p, DB, outfile=None, **kwargs):
    magma = kwargs.pop("magma", None)
    additional_level = kwargs.pop("additional_level", 1)
    grouptype = kwargs.pop("grouptype", "PSL2")
    try:
        _ = ZZ(p)
        base = QQ
    except TypeError:
        base = p.number_field()
    return BigArithGroup(
        p,
        DB,
        additional_level,
        base=base,
        grouptype=grouptype,
        cohomological=True,
        use_shapiro=False,
        magma=magma,
        outfile=outfile,
        **kwargs,
    )  # DEBUG: wish could put PGL2 (sometimes it works, and it's much faster)


def darmon_vonk_point(
    p,
    DB,
    D1,
    D2,
    prec,
    working_prec=None,
    magma=None,
    extra_conductor_1=1,
    extra_conductor_2=1,
    recognize_point="algdep",
    parity="all",
    degree_bound=8,
    outfile=None,
    guard=None,
    **kwargs,
):
    r"""
    The values are computed with ``prec + guard`` digits and returned with
    precision ``prec``: the evaluation of the lifted cocycle divides its
    scaled logarithms by `p^c`, `p^c` larger than the precision `n` of the
    cocycle, so that its values are right to `n - c` digits. The default
    ``guard=None`` takes the smallest ``guard`` with
    ``prec + guard - c >= prec`` (see
    :func:`darmonpoints.cohomology_arithmetic.lift_guard_digits`) when the
    base field is `\QQ`, and ``0`` otherwise; ``guard=0`` returns values
    right to ``prec - c`` digits, labelled so.

    EXAMPLES ::

    The invariant is only defined up to a root of unity, so the polynomial
    recognized may be the one of `J` or of `-J`::

        sage: from darmonpoints.darmonvonk import darmon_vonk_point
        sage: J = darmon_vonk_point(5, 1, 3, 13, 60, parity='+', recognize_point='algdep') # long time
        #### Starting computation of the Darmon-Vonk point ####
        ...
        f = 7*x^2 ...11*x + 7
    """
    if recognize_point not in ["algdep", "lindep", "all", "none"]:
        raise ValueError(
            "recognize_point (= '%s' ) should be one of 'algdep', 'lindep', 'all' or 'none'"
            % str(recognize_point)
        )
    if parity not in ["+", "-", "even", "odd", "all"]:
        raise ValueError("Parity should be one of '+', '-', 'even', 'odd' or 'all'")
    if outfile == "log":
        outfile = "%s_%s_%s-%s_%s-%s_%s_%s.log" % (
            p,
            DB,
            D1,
            extra_conductor_1,
            D2,
            extra_conductor_2,
            prec,
            datetime.datetime.now().strftime("%Y%m%d-%H%M%S"),
        )
        outfile = outfile.replace("/", "div")
        outfile = "/tmp/darmonvonkpoint_" + outfile
    if guard is None:
        try:
            guard = lift_guard_digits(ZZ(p), prec)
        except TypeError:
            guard = 0
    inner_prec = prec + guard
    if working_prec is None:
        working_prec = inner_prec

    max_degree = kwargs.get("max_degree", 16)

    fwrite("#### Starting computation of the Darmon-Vonk point ####", outfile)
    magma_seed = kwargs.get("magma_seed", None)
    if magma_seed is not None:
        fwrite("# magma_seed is set to %s" % magma_seed, outfile)
    else:
        magma_seed = ZZ.random_element(100000)
        fwrite("# magma_seed will be set to %s" % magma_seed, outfile)
        kwargs["magma_seed"] = magma_seed
    try:
        p = ZZ(p)
        fwrite("# F = Q", outfile)
    except TypeError:
        pass
    try:
        F = p.number_field()
        fwrite("# F = NumberField({fmin})".format(fmin=F.polynomial()), outfile)
    except AttributeError:
        F = QQ
    if working_prec is None:
        working_prec = max([2 * prec + 10, 30])
    fwrite("# D_B = %s" % str(DB), outfile)
    fwrite("# D1|conductor = %s|%s" % (D1, extra_conductor_1), outfile)
    fwrite(
        "# Calculation with p = %s and prec = %s (working_prec = %s)"
        % (p, prec, working_prec),
        outfile,
    )
    if outfile is not None:
        print("Partial results will be saved in %s" % outfile)

    Phi = kwargs.get("cocycle", None)
    if Phi is None:
        max_tries = kwargs.pop("max_tries", 10)
        ntries = 0
        while ntries < max_tries:
            try:
                G = kwargs.pop("G", None)
                if G is None:
                    fwrite("# Initializing S-arithmetic group...", outfile)
                    G = darmon_vonk_group(p, DB, magma=magma, outfile=None, **kwargs)
                G.get_embedding(max(2 * prec, inner_prec))
                Phi = darmon_vonk_overconvergent_cocycle(
                    G,
                    D1,
                    inner_prec,
                    lift=False,
                    extra_conductor=extra_conductor_1,
                    outfile=outfile,
                    **kwargs,
                )
                needs_lift = True
                break
            except RuntimeError as e:
                print("Runtime Error during calculation of overconvergent cocycle")
                print("Error: ", e)
                return []
            except (AssertionError, TypeError) as e:
                print("Assertion or Type Error:", e)
                ntries += 1
                print(f"NTRIES = {ntries} !!!!!")
                print("")
                continue
        if ntries == max_tries:
            print("Reached maximum number of tries")
            return []
    else:
        G = Phi.G
        kwargs.pop("G", None)  # Discard extra parameter G
        needs_lift = False

    if type(D2) is list:
        D2_list = D2
    else:
        D2_list = [D2]
    if type(extra_conductor_2) is list:
        extra_conductor_2_list = extra_conductor_2
    else:
        extra_conductor_2_list = [extra_conductor_2]

    K = Phi.phi0.parent().coefficient_module().base_ring()
    cycle_list = []
    for D2, extra_conductor_2 in product(D2_list, extra_conductor_2_list):
        if D2 == D1 and extra_conductor_2 == extra_conductor_1:
            fwrite(
                "# skipping pair (%s, %s) because it coincides with cocycle"
                % (D2, extra_conductor_2),
                outfile,
            )
            continue
        fwrite("# Initializing cycle...", outfile)
        fwrite("#  D2|conductor = %s|%s" % (D2, extra_conductor_2), outfile)
        try:
            theta0, factor = darmon_vonk_cycle(
                G,
                D2,
                working_prec,
                extra_conductor=extra_conductor_2,
                padic_field=K,
                outfile=outfile,
                **kwargs,
            )
            fwrite("#  Factor = %s" % factor, outfile)
            cycle_list.append((D2, extra_conductor_2, theta0, factor))
        except (ValueError, NotImplementedError, RuntimeError) as e:
            fwrite('Skipping because of "%s"' % str(e), outfile)
            continue
    if needs_lift:
        fwrite("# Lifting cocycle...", outfile)
        Phi.improve(inner_prec)

    if parity == "all":
        parity_list = ["+", "-", "even", "odd"]
    else:
        parity_list = [parity]
    ans_list = kwargs.get("result_list", None)
    if ans_list is None:
        ans_list = []
    scaling = kwargs.get("scaling", 1)
    for D2, extra_conductor_2, theta0, factor in cycle_list:
        theta = trace_cycle(G, theta0, twist=False)
        fwrite(35 * "#", outfile)
        fwrite(
            '# Integrating (%s|%s) and parity "%s"' % (D2, extra_conductor_2, parity),
            outfile,
        )
        fwrite(35 * "-", outfile)
        try:
            Jeven, Jodd = Phi._evaluate_at_cycle(theta)
            J0 = Phi.phi0.pair_with_cycle(theta0, multiplicative=True)
        except ValueError as e:
            print("Found error while integrating (%s). Skipping..." % e)
            continue
        for parity in parity_list:
            if parity == "even":
                J = Jeven
            elif parity == "odd":
                J = Jodd
            elif parity == "+":
                J = Jeven / Jodd
            elif parity == "-":
                J = Jeven * Jodd
            if parity != "odd":
                J *= J0
            print(f"factor = {factor}, scaling = {scaling}")
            J = J.add_bigoh(prec)
            try:
                p = ZZ(p)
                fwrite("F = QQ", outfile)
            except TypeError:
                pass
            try:
                F = p.number_field()
                fwrite(
                    "F.<{r}> = NumberField({fmin})".format(
                        r=F.gen(), fmin=F.polynomial()
                    ),
                    outfile,
                )
            except AttributeError:
                F = QQ
            fwrite(
                "K.<{g}> = Qp({p}, {prec}).extension({defpoly})".format(
                    g=K._names[0],
                    p=K.prime(),
                    prec=K.precision_cap(),
                    defpoly=K.defining_polynomial(exact=True),
                ),
                outfile,
            )
            fwrite("J = %s" % J, outfile)
            fwrite("# Norm(J) = %s" % J.norm(), outfile)
            recog_data = []
            Ftriv = construct_bigfield([D1, D2], magma, base=F, ringclassfield=False)
            if recognize_point in ["algdep", "all"]:
                for degree in range(2, degree_bound + 1):
                    Jg, ff = recognize_DV_algdep(J, degree, outfile=outfile)
                    if Jg is not None:
                        recog_data.append((Jg, ff))
                        break
            if recognize_point in ["lindep", "all"]:
                try:
                    print("Constructing field of definition...")
                    M = kwargs.get("field_of_definition", None)
                    if M is None:
                        M = construct_conjectural_field(
                            D1,
                            D2,
                            magma,
                            extra_conductor_1,
                            extra_conductor_2,
                            return_units=False,
                        )
                    fwrite(
                        "# Conjectured field of definition generated by polynomial %s"
                        % M.defining_polynomial(),
                        outfile,
                    )
                    if M.degree() > max_degree:
                        fwrite(
                            "# Too large for lindep (max_degree = %s), skipping."
                            % max_degree,
                            outfile,
                        )
                    else:
                        units = kwargs.get("allowed_units", None)
                        prime_list = kwargs.get(
                            "allowed_primes",
                            prime_list_candidates(
                                D1, D2, extra_conductor_1, extra_conductor_2
                            ),
                        )
                        fwrite("# Prime list = %s" % prime_list, outfile)
                        ans = recognize_DV_lindep(
                            J, M, prime_list, units=units, outfile=outfile, **kwargs
                        )
                        if ans is not None:
                            recog_data.append(ans)
                except KeyboardInterrupt:
                    "Recognition interrupted..."
            if len(recog_data) == 0:
                ans_list.append(
                    (
                        J,
                        None,
                        parity,
                        D1,
                        extra_conductor_1,
                        D2,
                        extra_conductor_2,
                        Ftriv,
                    )
                )
            elif len(recog_data) == 1:
                ans_list.append(
                    (
                        J,
                        recog_data[0],
                        parity,
                        D1,
                        extra_conductor_1,
                        D2,
                        extra_conductor_2,
                        Ftriv,
                    )
                )
            else:
                ans_list.append(
                    (
                        J,
                        recog_data,
                        parity,
                        D1,
                        extra_conductor_1,
                        D2,
                        extra_conductor_2,
                        Ftriv,
                    )
                )
    return ans_list


def admissible_discriminants(p, D, bound, level=1, magma=None):
    # The parameter magma is ignored (kept for backwards compatibility)
    ans = []
    try:
        F = p.number_field()
        x = F["x"].gen()
        a, b = D
        u0 = F.units()[0]
        for n0, u in product(
            [1, -1, u0, -u0],
            sum([F.elements_of_norm(nZ) for nZ in range(2, bound)], []),
        ):
            n = n0 * u
            try:
                K = F.extension(x**2 - n, names="z")
                z = K.gen()
            except ValueError:
                continue
            B = QuaternionAlgebra(F, a, b)
            if quadratic_field_embeds_in_quaternion_algebra(K, B):
                if len(K.units()) > len(F.units()):
                    ans.append(n)
    except AttributeError:
        F = QQ
        facts = [o[0] for o in ZZ(D).factor()] + [ZZ(p)]
        facts_level = [o[0] for o in ZZ(level).factor()]
        for n in range(1, bound):
            if n != fundamental_discriminant(n):
                continue
            field_embeddable = all(kronecker_symbol(n, ell) in [-1, 0] for ell in facts)
            level_embeddable = all(
                kronecker_symbol(n, ell) in [1, 0] for ell in facts_level
            )
            if field_embeddable and level_embeddable and n % p != 0:
                ans.append(n)
    return ans


def darmon_vonk_cocycle(
    G,
    D,
    prec,
    extra_conductor=1,
    padic_field=None,
    hecke_data=None,
    outfile=None,
    **kwargs,
):
    ## To define the cocycle
    scaling = kwargs.get("scaling", 1)
    GG = G.large_group()
    GGp = G.small_group()
    F_to_Qp = G.base_ring_local_embedding(prec)
    p = G.prime()
    base_point = kwargs.get("base_point", None)
    if base_point is None:
        base_point = ComplexField(100)(0.8312, 1.3621)
    elif base_point == "random":
        base_point = ComplexField(100).random_element(2)
        if base_point.imag() < 0:
            base_point = base_point.conjugate()
    gamma_tau, tau_p = GG.embed_order(
        p,
        D,
        prec,
        extra_conductor=extra_conductor,
        outfile=outfile,
        F_to_Qp=F_to_Qp,
        padic_field=padic_field,
        **kwargs,
    )
    K = tau_p.parent()
    V = Divisors(K)
    f = lambda g, v: g.matrix().change_ring(K) * v
    HDiv = CohArbitrary(GG, V, action_map=f)
    HpDiv = CohArbitrary(GGp, V, action_map=f)

    DVCoh = DVCocycle(GG, base_point, gamma_tau, tau_p)
    phi0 = HDiv(DVCoh)

    if scaling != 1:
        phi0 *= scaling

    assert phi0.check_cocycle_property(), "Cocycle property not satisfied!"

    if hecke_data is not None:
        q, pol = hecke_data
        pol = QQ["x"](pol)
        phi0 = HDiv.act_by_poly_hecke(phi0, q, pol)

    if not all(o.degree() == 0 for o in phi0.values()):
        raise ValueError(
            "Not zero-degree-valued: %s" % (str([o.degree() for o in phi0.values()]))
        )
    return phi0


def darmon_vonk_cycle(
    G,
    D,
    prec,
    extra_conductor=1,
    padic_field=None,
    hecke_data=None,
    outfile=None,
    extra_data=False,
    **kwargs,
):
    p = G.prime()
    F_to_Qp = G.base_ring_local_embedding(prec)
    scaling = kwargs.get("scaling", 1)
    GG = G.large_group()
    Gp = G.small_group()
    F = G.F
    gamma_zeta, zeta = GG.embed_order(
        p,
        D,
        prec,
        F_to_Qp=F_to_Qp,
        padic_field=padic_field,
        extra_conductor=extra_conductor,
        outfile=outfile,
        **kwargs,
    )
    conjugate = kwargs.get("conjugate", False)
    if conjugate:
        zeta = zeta.trace() - zeta
    K = zeta.parent()
    Div = Divisors(K)
    H1 = OneChains(GG, Div)
    compute_degree_zero = kwargs.pop("compute_degree_zero", True)
    if compute_degree_zero:
        D1 = Div(zeta)
    else:
        D1 = Div(zeta) - Div(zeta.trace() - zeta)
    ans0 = H1({GG(gamma_zeta): D1})
    assert ans0.is_cycle(), "We expected to get a cycle!"
    if hecke_data is not None:
        q, pol = hecke_data
        pol = QQ["x"](pol)
        ans0 = ans0.act_by_poly_hecke(q, pol)

    if scaling != 1:
        ans0 = ans0.mult_by(scaling)

    if compute_degree_zero:
        theta, mult = ans0.zero_degree_equivalent(allow_multiple=True)
    else:
        theta, mult = ans0, 1
    if extra_data:
        return theta, mult * scaling, gamma_zeta, zeta
    return theta, mult * scaling


def trace_cycle(G, theta, twist=False):
    Div = theta.parent().coefficient_module()
    K = Div.base_ring()
    prec = K.precision_cap()
    Gp = G.small_group()
    HpDiv = OneChains(Gp, Div)
    wpmat = G.embed(G.wp(), prec).change_ring(K)
    theta1 = HpDiv({})
    if (distinguished_open == "Uinf") == twist:  # DEBUG - this is awful
        for gamma, D in theta:
            for _, h in G.get_covering(1):
                hg = Gp(
                    G.reduce_in_amalgam(
                        h * gamma.conjugate_by(G.wp() ** -1).quaternion_rep
                    )
                )
                theta1 += HpDiv({hg: Gp(h) * (wpmat * D)})
    else:
        for gamma, D in theta:
            for h in G.get_BT_reps():
                hg = Gp(G.reduce_in_amalgam(h * gamma.quaternion_rep))
                theta1 += HpDiv({hg: Gp(h) * D})
    return theta1


class DVCocycle(SageObject):
    def __init__(self, G, x0, gamma_tau, tau_p):
        self._G = G
        self._x0 = x0
        K = tau_p.parent()
        prec = K.precision_cap()
        CC = x0.parent()
        vinf = G.get_archimedean_embedding(CC.precision())

        gtau_quat = gamma_tau.quaternion_rep
        if hasattr(gtau_quat, "nrows"):
            trd, nrd = gtau_quat.trace(), gtau_quat.determinant()
        else:
            trd, nrd = gtau_quat.reduced_trace(), gtau_quat.reduced_norm()
        aa, bb, cc, dd = vinf(gtau_quat).list()
        try:
            F_to_R = trd.parent().real_embeddings(CC.precision())[
                0
            ]  # DEBUG: hard coded first embedding
        except AttributeError:
            F_to_R = lambda x: CC(0).real().parent()(x)
        if cc == 0:
            assert bb == 0, "Expected diagonal matrix but it is not: bb = %s" % bb
            self._tau_inf = aa.parent()(0)
            self._tau_inf_bar = Infinity
            self._t0 = 5 * CC.gen()
        else:
            self._tau_inf = (aa - dd + F_to_R(trd**2 - 4 * nrd).sqrt()) / (2 * cc)
            self._tau_inf_bar = (aa - dd - F_to_R(trd**2 - 4 * nrd).sqrt()) / (2 * cc)
            t0 = intersect_geodesic_arcs(
                self._tau_inf,
                self._tau_inf_bar,
                Infinity,
                ZZ(65) / 101 * self._tau_inf + ZZ(36) / 101 * self._tau_inf_bar,
            )
            assert t0 is not None, "Could not find intersection!"
            self._t0 = t0

        self._tau = tau_p
        tau = self._tau
        self._gamma_tau = gamma_tau

        action_map = lambda g, x: act_flt(vinf(g.quaternion_rep), x)
        action = ArithAction(G, CC, action_map)
        CC._unset_coercions_used()
        CC.register_action(action)

        action_map = lambda g, x: act_flt(G.get_embedding(prec)(g.quaternion_rep), x)
        action = ArithAction(G, K, action_map)
        K._unset_coercions_used()
        K.register_action(action)

    def all_matrix_candidates(self, gamma):
        r"""
        Returns a list S of matrices in G satisfying
        g * (x1, gamma1*x1) meets (x2, gamma2*x2) => g belongs to S.
        """
        verbose("Finding all matrix candidates for gamma = %s" % gamma)
        x0 = self._x0
        gamma1 = self._gamma_tau
        x1 = self._t0
        m1 = list(set(self._G.mat_list(x0, self._G(gamma) * x0, check_fundom=True)))
        m2 = list(set(self._G.mat_list(x1, self._G(gamma1) * x1, check_fundom=True)))
        ans = [g1 * g2**-1 for g1, g2 in product(m1, m2)]
        return [self._G(o) for o in list(set(ans))]

    def evaluate(self, gamma):
        verbose("Called evaluate at gamma = %s" % gamma)
        HH = HyperbolicPlane().UHP()
        Div = Divisors(self._tau.parent())
        if gamma.quaternion_rep == 1 or gamma.quaternion_rep == -1:
            return Div(0)
        x0 = self._x0
        gamma_of_x0 = gamma * x0
        tau = x0.parent()(self._tau_inf)
        tau_bar = x0.parent()(self._tau_inf_bar)
        ans = Div(0)
        c1 = HH.get_geodesic(x0, gamma_of_x0)
        for g in self.all_matrix_candidates(gamma):
            gtau = g * tau
            gtau_bar = g * tau_bar
            c2 = HH.get_geodesic(gtau, gtau_bar)
            if intersect_geodesic_arcs(x0, gamma_of_x0, gtau, gtau_bar) is not None:
                ans += angle_sign(c1, c2) * (g * Div(self._tau))
        return Div([(n.sign(), P) for P, n in ans])


def prime_list_candidates(D1, D2, extra_conductor_1=1, extra_conductor_2=1):
    r"""
    The primes `\ell` dividing `(D_1 D_2 - x^2)/4` for some `x`, and not split in
    `\QQ(\sqrt{D_1})` nor in `\QQ(\sqrt{D_2})`. Here `D_i` is the discriminant of the
    order that ``Di`` stands for (see :func:`darmonpoints.util.discriminant_conductor`;
    the maximal order for a fundamental discriminant or a radicand like 3), multiplied by
    the square of ``extra_conductor_i``.

    EXAMPLES::

        sage: from darmonpoints.darmonvonk import prime_list_candidates
        sage: prime_list_candidates(92, 12)
        [2, 3, 5, 17, 31, 53, 89]
        sage: prime_list_candidates(3, 13) == prime_list_candidates(12, 13)
        True

    The order of discriminant `588 = 12 \cdot 7^2` (of conductor 7 in `\QQ(\sqrt{3})`)::

        sage: L = prime_list_candidates(92, 588); len(L), L[:10]
        (39, [2, 3, 5, 17, 31, 53, 89, 113, 127, 137])
        sage: L == prime_list_candidates(92, 12, extra_conductor_2=7)
        True
    """
    prime_list = set([])
    try:
        D1 = D1.norm().abs()
        D2 = D2.norm().abs()
        D1D2 = D1 * D2
    except AttributeError:
        (dK1, f1), (dK2, f2) = discriminant_conductor(D1), discriminant_conductor(D2)
        D1D2 = (
            dK1
            * f1**2
            * dK2
            * f2**2
            * extra_conductor_1**2
            * extra_conductor_2**2
        )
    for x in range(RR(D1D2).sqrt().ceil()):
        res = D1D2 - x * x
        if res % 4 == 0:
            for p, _ in (res // 4).factor():
                if kronecker_symbol(D1, p) != 1 and kronecker_symbol(D2, p) != 1:
                    prime_list.add(p)
    return sorted(list(prime_list))
