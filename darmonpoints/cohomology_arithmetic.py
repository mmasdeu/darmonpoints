######################
##                  ##
##    ARITHMETIC    ##
##    COHOMOLOGY    ##
##                  ##
######################
r"""

TESTS:

sage: from darmonpoints.findcurve import find_curve
sage: from darmonpoints.cohomology_abstract import *
sage: from darmonpoints.sarithgroup import *
sage: from darmonpoints.util import *
sage: from darmonpoints.cohomology_arithmetic import *
sage: F.<r> = QuadraticField(5)
sage: P = F.ideal(3/2*r + 1/2)
sage: D = F.ideal(3)
sage: abtuple = quaternion_algebra_invariants_from_ramification(F,D,F.real_places()[:1])
sage: G = BigArithGroup(P,abtuple, F.ideal(1), grouptype = 'PSL2',outfile = "/tmp/darmonpoints.tmp")
sage: H = ArithCoh(G)
sage: primes = F.primes_of_degree_one_list(10)
sage: H.hecke_matrix(primes[0]).charpoly()
x^2 + 8*x + 16
sage: ell = F.ideal(1/2*r + 5/2)
sage: H.hecke_matrix(ell).charpoly()
x^2 + 4*x + 4

The Hecke operators are computed with elements of totally positive reduced
norm, so they commute with the involution at infinity and their eigenvalues
are the a_q of the elliptic curve of conductor P*D::

sage: E = EllipticCurve(F, [1/2*r + 1/2, 0, 0, -3/2*r - 363/2, 1251/2*r - 4815/2])
sage: E.conductor() == P * D
True
sage: [q.norm() + 1 - E.reduction(q).cardinality() for q in [primes[0], ell]]
[-4, -2]
"""

import operator
import os
from collections import defaultdict
from copy import deepcopy
from itertools import chain, groupby, islice, product, starmap, tee
from time import sleep

from sage.arith.all import dedekind_sum, gcd, lcm, xgcd
from sage.categories.action import Action
from sage.categories.homset import Hom
from sage.groups.group import AlgebraicGroup
from sage.matrix.constructor import Matrix, block_matrix, matrix
from sage.matrix.matrix_space import MatrixSpace
from sage.misc.cachefunc import cached_method
from sage.misc.misc_c import prod
from sage.misc.persist import db, db_save
from sage.misc.verbose import verbose
from sage.modular.pollack_stevens.distributions import OverconvergentDistributions
from sage.modular.pollack_stevens.padic_lseries import log_gamma_binomial
from sage.modules.free_module_element import free_module_element, vector
from sage.parallel.decorate import fork, parallel
from sage.rings.all import (
    RR,
    ComplexField,
    FiniteField,
    LaurentSeriesRing,
    PolynomialRing,
    Qp,
    QuadraticField,
    RealField,
    Zmod,
    Zp,
    polygen,
)
from sage.rings.infinity import Infinity as oo
from sage.rings.number_field.number_field import NumberField
from sage.structure.element import ModuleElement, MultiplicativeGroupElement
from sage.structure.parent import Parent
from sage.structure.sage_object import SageObject, load, save
from sage.structure.unique_representation import UniqueRepresentation

from .arithgroup_io import MagmaForbiddenError
from .cohomology_abstract import *
from .ocbianchi import BianchiDistributions, left_ps_adjuster
from .ocmodule import OCVn, our_adjuster, ps_adjuster
from .representations import *
from .representations import TrivialAction
from .util import *
from .util import _ProgressBar


def get_overconvergent_class_matrices(
    p,
    E,
    prec,
    sign_at_infinity,
    use_ps_dists=False,
    use_sage_db=False,
    progress_bar=False,
):
    # If the moments are pre-calculated, will load them. Otherwise, calculate and
    # save them to disk.
    if use_ps_dists is False:
        raise NotImplementedError(
            "Must use distributions from Pollack-Stevens code in the split case"
        )

    sgninfty = "plus" if sign_at_infinity == 1 else "minus"
    dist_type = "ps" if use_ps_dists is True else "fm"
    fname = "moments_%s_%s_%s_%s_%s.sobj" % (
        p,
        E.cremona_label(),
        sgninfty,
        prec,
        dist_type,
    )
    if use_sage_db:
        try:
            Phi = db(fname)
            return Phi
        except OSError:
            pass
    phi0 = E.pollack_stevens_modular_symbol()
    if sign_at_infinity == 1:
        phi0 = phi0.plus_part()
    elif sign_at_infinity == -1:
        phi0 = phi0.minus_part()
    else:
        assert sign_at_infinity == 0
        phi0 = phi0.plus_part() + phi0.minus_part()
    phi0 = 1 / gcd([val.moment(0) for val in phi0.values()]) * phi0
    verbose("Lifting..")
    Phi = phi0.lift(p, M=prec - 1, algorithm="greenberg", eigensymbol=True)
    verbose("Done lifting.")
    Phi._liftee = phi0
    return Phi


def lift_guard_digits(p, prec):
    r"""
    The number `g` of extra moments with which to lift so that integrals
    against the lift are right to ``prec + 1`` digits: the smallest `g \geq 1`
    with `g > \lfloor \log_p(\mathrm{prec} + g) \rfloor`.

    With `N = \mathrm{prec} + g` moments, the moment `m` is known modulo
    `p^{N - m}`, and the integrals lose `\max_{m \leq N} v_p(m) = \lfloor
    \log_p N \rfloor` digits (the pairing divides the moment `m` by `m`):
    they are right to `N - \lfloor \log_p N \rfloor \geq \mathrm{prec} + 1`
    digits.

    EXAMPLES::

        sage: from darmonpoints.cohomology_arithmetic import lift_guard_digits
        sage: [lift_guard_digits(3, 60), lift_guard_digits(5, 60), lift_guard_digits(5, 230), lift_guard_digits(7, 20)]
        [4, 3, 4, 2]
    """
    p = ZZ(p)
    g = 1
    while g <= ZZ(prec + g).exact_log(p):
        g += 1
    return g


def get_overconvergent_class_quaternionic(
    P,
    phiE,
    G,
    prec,
    sign_at_infinity,
    sign_ap,
    use_ps_dists=False,
    use_sage_db=False,
    progress_bar=False,
    Ename="unknown",
    guard=None,
):
    r"""
    The overconvergent lift of ``phiE``, with ``prec + guard`` moments.

    The moment `m` of the lift is known modulo `p^{N - m}` (`N` the number of
    moments: the filtration of overconvergent distributions). Pairing it with
    `x^m / m` (as :func:`darmonpoints.integrals.integrate_H1` does) loses
    `v_p(m)` digits, so the integrals are right to `N - \lfloor \log_p N
    \rfloor` digits. The default ``guard`` (``lift_guard_digits(p, prec)``)
    makes them right to ``prec + 1`` digits; ``guard = 0`` lifts with
    ``prec`` moments.
    """
    try:
        p = ZZ(P)
        Pnorm = p
        F = QQ
    except TypeError:
        p = ZZ(P.norm().factor()[0][0])
        Pnorm = ZZ(P.norm())
        F = P.number_field()

    if Pnorm != p:
        raise NotImplementedError("For now I can only work over totally split")

    if guard is None:
        guard = lift_guard_digits(p, prec)
    prec = prec + guard
    base_ring = Zp(p, prec)

    # The group elements act on the moments through their p-adic matrices at the
    # current precision of the embedding (ArithGroupElement.matrix), which
    # BigArithGroup starts at 200: raise it above the precision of the lift, or
    # the moments are only right modulo p^200 (silently: the action matrices are
    # stored as integers). Raised to the working precision of darmon_point
    # (2 prec + 10), which darmon_point reaches anyway (it builds the homology
    # cycle before the lift): with exactly prec digits, some entries (sums of
    # products by the splitting matrices) are known to one digit less.
    try:
        needed = max(2 * prec + 10, 30)
        if G.embedding_precision() < needed:
            G.get_embedding(needed)
    except AttributeError:
        pass

    sgninfty = "plus" if sign_at_infinity == 1 else "minus"
    dist_type = "ps" if use_ps_dists is True else "fm"
    fname = "moments_%s_%s_%s_%s_%s.sobj" % (p, Ename, sgninfty, prec, dist_type)
    if use_sage_db:
        try:
            Phivals = db(fname)
            CohOC = ArithCohOverconvergent(G, base=base_ring, use_ps_dists=use_ps_dists)
            CohOC._coeff_module = Phivals[0].parent()
            VOC = CohOC.coefficient_module()
            Phi = CohOC([VOC(o) for o in Phivals])
            return Phi
        except OSError:
            pass
    verbose("Computing moments...")
    CohOC = ArithCohOverconvergent(G, base=base_ring, use_ps_dists=use_ps_dists)
    CohOC.P_gen = G.ideal_p
    Phi0 = CohOC(phiE)
    verbose("Now lifting...")
    Phi = CohOC.improve(Phi0, prec=prec, sign=sign_ap, progress_bar=progress_bar)
    if use_sage_db:
        raise NotImplementedError
    verbose("Done.")
    Phi["liftee"] = phiE
    Phi["sign_ap"] = sign_ap
    return Phi


def get_overconvergent_class_bianchi(
    P,
    phiE,
    G,
    prec,
    aP,
    aPbar,
    sign_at_infinity=1,
    sign_ap=1,
    progress_bar=False,
    Ename="unknown",
):
    p = ZZ(P.norm().factor()[0][0])
    Pnorm = ZZ(P.norm())
    F = P.number_field()
    pOF = [o for o, _ in F.ideal(p).factor()]
    Pbar = pOF[0] if P == pOF[1] else pOF[1]
    assert P * Pbar == F.ideal(p)

    if Pnorm != p:
        raise NotImplementedError("For now I can only work over totally split")

    base_ring = Zp(p, prec)
    if sign_at_infinity == 0:
        sgninfty = "zero"
    elif sign_at_infinity == 1:
        sgninfty = "plus"
    elif sign_at_infinity == -1:
        sgninfty = "minus"
    else:
        raise ValueError(
            "sign_at_infinity (= %s) should be one of -1, 0, 1" % sign_at_infinity
        )

    verbose("Computing moments...")
    CohOC = ArithCohBianchi(G, base=base_ring)
    Phi0 = CohOC(phiE)
    pi, pi_bar = (o.gens_reduced()[0] for o, _ in G.F.ideal(G.prime()).factor())
    if F.ideal(pi) != G.ideal_p:
        pi, pi_bar = pi_bar, pi
    assert F.ideal(pi) == G.ideal_p
    CohOC.P_gen = pi
    CohOC.Pbar_gen = pi_bar
    Phi0._aP = aP
    Phi0._aPbar = aPbar

    verbose("Now lifting...")
    Phi = CohOC.improve(Phi0, prec=prec, sign=sign_ap, progress_bar=progress_bar)
    Phi._aP = aP
    Phi._aPbar = aPbar
    verbose("Done.")
    Phi["liftee"] = phiE
    Phi["sign_ap"] = sign_ap
    return Phi


class ArithCohElement(CohomologyElement):
    r"""
    Class for working with arithmetic cohomology elements. In particular,
    can handle elements of H^1(G,D), where G = congruence subgroup and D
    is a module of distributions.

    The coefficient module (e.g. D) is self.parent().coefficient_module().

    Initialised by giving the parent arithmetic cohomology group - an ArithCoh
    object - and %data%.

    This should work equally well for classical and Bianchi modular forms.
    This choice is encoded (and hard-coded) in the ArithCoh parent class:
    in particular, it determines the choice of distribution modules used,
    e.g. either 1- or 2-variable distributions.
    """

    def __init__(self, parent, data):
        ## dictionary of coefficients of the p-adic L-series
        self._Lseries_coefficients = {}
        self._attribute_dict = {}
        super().__init__(parent, data)

    def __getitem__(self, ky):
        return self._attribute_dict[ky]

    def __setitem__(self, ky, val):
        self._attribute_dict[ky] = val

    def _repr_(self):
        return "Arithmetic cohomology class in %s" % self.parent()

    def evaluate(self, g, he=None, check=True, twist=False, at_identity=False):
        r"""
        If he is None, then gamma1 should be in Gamma0(p), and return the value of the cocycle at g.
        If he is not None, then g is assumed to be in Gamma, and return the evaluation of the corresponding
        element in the Coinduced module, via Shapiro's isomorphism.
        """
        if he is None:
            return super().evaluate(g, at_identity=at_identity)
        G = self.parent().S_arithgroup()
        try:
            g = g.quaternion_rep
        except AttributeError:
            pass
        if check:
            hp = G.reduce_in_amalgam(he, return_word=False)
            he = hp**-1 * he  # So that h = hp * he
        newg = G.reduce_in_amalgam(he * g, return_word=False)
        if twist:
            newg = newg.conjugate_by(G.wp())
            if check:
                hp = hp.conjugate_by(G.wp())
        if check:
            return G.Gpn(hp) * super().evaluate(newg, at_identity=at_identity)
        else:
            return super().evaluate(newg, at_identity=at_identity)

    def Tq_eigenvalue(self, ell, check=True):
        r"""
        Computes the eigenvalue of the T_q operator (where q = ell in the input)
        acting on the cohomology class self.

        Warning: assumes that self IS a Hecke eigenclass, and that the eigenvalue
        thus exists.
        """
        # Assume that self IS a hecke eigenclass
        if hasattr(self, "elliptic_curve"):
            return self.elliptic_curve.ap(ell)
        try:
            f0 = self["liftee"]
        except KeyError:
            f0 = self
        f = f0.parent().apply_hecke_operator(f0, ell)
        ans = ZZ(f / f0)
        if check:
            assert (ans * f0).values() == f.values()
        return ans

    def evaluate_cuspidal_modsym_at_cusp_list(self, cusp_list, j=None, q=None):
        r"""
        Takes arithmetic cohomology class Phi (=self) in H^1(G,D) and evaluates it at a list of
        cusp (cusp_list). Fundamentally calls the function evaluate_at_cusp_list, which inverts
        the natural map delta from modular symbols to arithmetic cohomology.

        The key functionality of this particular function is a toggle for killing Eisenstein
        contributions: the lift of self to a modular symbol need not be a cuspidal eigensymbol,
        since it can be polluted by anything in the kernel of delta. Since this kernel is
        Eisenstein, it is killed by T_q - N(q) - 1 for suitable primes q in the underlying field.

        Input:
            - cusp list: list of cusps with coefficients. Represented as pairs (n,(a,c)),
                where n is the coefficient and (a,c) represents the cusp a/c.

            - j  : if specified, returns the jth moment of the resulting distribution.
                   if not, returns the whole distribution. Can be int (classical) or tuple (Bianchi).

            - q (int) : auxiliary prime used to kill Eisenstein contributions. If set to
                -1, ignores this completely. If not, computes a prime q and applies
                T_q - q - 1 to recover a cuspidal eigensymbol by killing Eisenstein part.

        Output:
            either a distribution (if j = None) or the jth moment of this distribution (else).
        """
        V = self.parent().coefficient_module()  ## Working in H^1(G,V)
        K = V.base_ring()  ## p-adic ring
        p = K.prime()  ## underlying prime
        G = self.parent().group()  ## arithmetic group Gamma
        N = G.level  ## level of Gamma
        x = ZZ["x"].gen()

        ## If we are killing the Eisenstein part, compute a suitable prime to use
        if q is None:
            q = ZZ(1)
            while (N * p) % q == 0:
                q = q.next_prime()

        ## If we are killing the Eisenstein part, then apply T_q - q - 1 to kill it
        scale = 1
        if q != -1:
            ## rescale by 1/(a_q - q - 1) so this operator is a projector to the cuspidal part
            scale = (self.Tq_eigenvalue(q) - q - 1) ** -1
            ans = self.parent().coefficient_module()(0)
            ## Loop over all the matrices g in T_q, and for each g generate a new cusp list from this
            for g in G.get_hecke_reps(q):
                g_inv = M2Z(g.adjugate())
                new_cusp_list = []
                a, b, c, d = g_inv.list()
                for n, cc in cusp_list:
                    new_cusp_list.append(
                        (n, (a * cc[0] + b * cc[1], c * cc[0] + d * cc[1]))
                    )
                ## Evaluate at this new list of cusps, and then hit the output - a distribution - with the Hecke matrix g
                ans += g * self.evaluate_at_cusp_list(
                    new_cusp_list
                )  # [(n, cc.apply(g_inv.list())) for n, cc in cusp_list]
            ans -= (q + 1) * self.evaluate_at_cusp_list(cusp_list)
        else:
            ## We're *not* killing the Eisenstein part. Just evaluate at the cusps here
            ans = self.evaluate_at_cusp_list(cusp_list)

        ## Return either whole distribution or just jth moment, depending on input
        if j is None:
            return ans._rmul_(scale)
        else:
            return scale * ans.evaluate_at_poly(x**j)

    @cached_method
    def cusp_boundary_element(self, cusp):
        r"""
        Function to explicitly realise a parabolic arithmetic cohomology class
        as a coboundary after restriction to the stabiliser of a cusp. This should
        work for any coefficient module on which the action of Sigma_0(p) is encoded
        in linear algebra.

        Input is a specific choice of cusp, as a tuple (a,c), representing a/c in P^1(F).
        Then computes the stabiliser of this cusp inside the group G=Gamma. We assume that
        self is in the kernel of restriction to this cusp, which will be the case
        for any lift of a cuspidal class to overconvergent coefficients. Then we
        set up a linear algebra problem to compute an element v in V such that self(gamma) = v|gamma^-1 - v
        for all gamma in Stab_G(a/c).

        Returns this v.
        """
        H = self.parent()  ## Cohomology group
        V = H.coefficient_module()  ## Coefficient module in H^1(G,V)
        K = V.base_ring()  ## p-adic ring
        prec = K.precision_cap()
        G = H.group()  ## Gamma
        a, c = cusp

        ## Find element of SL2 representing this cusp
        try:  ## if we're working over QQ
            g, d, b = a.xgcd(-c)
        except (
            AttributeError
        ):  ## xgcd doesn't work over F != QQ; compute directly in this case
            if a.gcd(c) != 1:
                raise ValueError("a, c not coprime.")
            F = G.base_field().ring_of_integers()
            ideal_c = F.ideal(c)
            d = next(x for x in ideal_c.residues() if a * x - 1 in ideal_c)
            b = (1 - a * x) / c
        assert a * d - b * c == 1  ## Check we really are in SL2

        gamma = Matrix([[a, b], [c, d]])  ## gamma represents cusp a/c

        ## Compute generators of a finite index subgroup of the stabiliser of gamma in G.
        ## Tlist will be a list of matrices in this stabiliser.
        Tlist = G.compute_cusp_stabiliser(gamma)

        ## Now set up our linear system Av = b; A is a stack of the matrices in Tlist acting
        ## on the coefficients V, and b is a stack of the vectors corr. to values of self at Tlist
        A = (
            V.acting_matrix(Tlist[0], prec + 1).change_ring(K) - 1
        )  ## Initialise at first elt of Tlist
        b = self.evaluate(Tlist[0])._val  ## Initialise at first elt of Tlist
        for T in Tlist[1:]:  ## Create rest of stack
            A = A.stack(V.acting_matrix(T, prec + 1).change_ring(K) - 1)
            b = b.stack(self.evaluate(T)._val)
        ## Solve for v. check=False makes computation work even with varying precision in Zp
        ans = V(A.solve_right(b, check=False))
        return ans

    def evaluate_at_cusp_list(self, cusp_list):
        """
        Our cohomology class, in H^1(G,V), is the image of a modular symbol Phi in Symb_G(V)under the natural
        connecting map in cohomology. This function computes the value Phi(D), where D is a divisor.

        D is represented by input cusp_list, which is a list of pairs (n,cusp), where n is the coefficient
        (an integer) and cusp is a tuple (a,c) representing a/c; e.g. [(1,(3,4)),(-2,(1,0))] gives
        D = [3/4] - 2[inf].

        Returns the value Phi(D) as an element of V.
        """
        symb = 0
        ## Run over all cusps in the divisor one by one
        for n, cusp in cusp_list:
            gamma, A = self.parent().group().find_matrix_from_cusp(cusp)
            ## Use formula for inversion of connecting map: for formula, see paper 'Explicit Bianchi p-adic...'
            symb += n * (
                gamma**-1
                * (
                    self.evaluate(gamma)
                    + self.cusp_boundary_element((A[0, 0], A[1, 0]))
                )
            )
        return symb

    @cached_method
    def BI(self, h, j=None):  # Returns \int_{h \Z_p} z^j \Phi\{0 \to \infy\}
        r"""
        BI = 'Basic Integral'. Computes the basic integrals required in the computation
        of the p-adic L-function.

        Input a 2x2 matrix h in SL2(OK) (which embeds as an element of Sigma_0(p)), and a value j.

        Options for j:

        - classical case: specify a non-negative integer j. Then returns the value
                BI_{h,j} := Int_{h.Zp} z^j . d Phi{0 --> infty},
            that is, the value of the distribution Phi{0 --> infty} at the function z^j x
            the indicator function of the open set h.Zp.

        - Bianchi case: specify a tuple (k,l). Then returns the value
                BI_{h,j} := Int_{h.(Zp x Zp)} x^k y^l . d Phi{0 --> infty},
            that is, the value of the distribution Phi{0 --> infty} at the function x^k y^l x
            the indicator function of the open set h.(Zp x Zp).

        - do not specify j. Then returns the the distribution mu whose moments are
            BI_{h,j}.

        """
        V = self.parent().coefficient_module()  ## Module V in H^1(G,V)
        p = V.base_ring().prime()  ## base ring is p-adics, p underlying prime
        x = ZZ["x"].gen()
        scale = ZZ(self.Tq_eigenvalue(p)) ** -1  ## U_p eigenvalue

        ## make cusp_list corresponding to {h.0 --> h.inf} = [h.inf] - [h.0]
        cusp_list = [(1, (h[0, 1], h[0, 0])), (-1, (h[1, 1], h[1, 0]))]
        symb = self.evaluate_cuspidal_modsym_at_cusp_list(cusp_list)

        ## now act on result by h: put h into Sigma0 (or Sigma0^2, Bianchi case), then apply h^-1 on left
        a, b, c, d = h.list()
        g = V.Sigma0()(Matrix(ZZ, 2, 2, [-a, b, -c, d]))
        ans = (g * symb)._rmul_(scale)

        ## Check if we're returning the whole distribution or just the jth moment, then return
        if j is None:
            return ans
        else:
            return ans.moment(j)

    def get_Lseries_term(self, n, cov=None):
        r"""
        Return the `n`-th coefficient of the `p`-adic `L`-series attached to an
        element phi of H^1(G,D).

        Passes to parent and runs the function there to account for differences
        between classical and Bianchi; it will go to ArithCoh and ArithCohBianchi
        respectively.

        If running in the classical case, n should be an integer, and we return the
        coefficient of z^n. If in the Bianchi case, n should be a tuple (j,k),
        and we return the coefficient of z^j * w^k.
        """
        return self.parent().get_Lseries_term(self, n, cov)


class ArithCoh(CohomologyGroup, UniqueRepresentation):
    r"""
    Class for computing with arithmetic cohomology groups.

    Parent class for ArithCohElement.

    Initialised by inputting an arithmetic group G, and the
    coefficient module.
    """

    Element = ArithCohElement

    def __init__(self, G, V=None, **kwargs):
        if V is None:
            base_ring = kwargs.get("base_ring", ZZ)
            V = base_ring**1
            Gs = G.small_group()
            Gs._unset_coercions_used()
            Gs.register_action(TrivialAction(Gs, V))
            Gs.B._unset_coercions_used()
            Gs.B.register_action(TrivialAction(Gs.B, V))
        self._S_arithgroup = G
        self._use_ps_dists = kwargs.get("use_ps_dists", False)
        self._use_shapiro = G._use_shapiro
        if self._use_shapiro:
            super().__init__(G.large_group(), CoIndModule(G, V), **kwargs)
        else:
            super().__init__(G.small_group(), V, **kwargs)

    def use_shapiro(self):
        return self._use_shapiro

    def S_arithgroup(self):
        return self._S_arithgroup

    def _element_constructor_(self, data):
        if isinstance(data, list):
            V = self.coefficient_module()
            return self.element_class(self, [V(o) for o in data])
        elif isinstance(data, ArithCohElement):
            G = self.group()
            V = self.coefficient_module()
            try:
                prec = V.base_ring().precision_cap()
            except AttributeError:
                prec = None
            try:
                data = data["liftee"]
            except KeyError:
                pass
            try:
                vals = [
                    V(data.evaluate(g).moment(0), normalize=False).lift(M=prec)
                    for g in G.gens()
                ]
            except (AttributeError, TypeError) as e:
                try:
                    vals = [
                        V(data.evaluate(g), normalize=False).lift(M=prec)
                        for g in G.gens()
                    ]
                except (AttributeError, TypeError) as e:
                    vals = [V(data.evaluate(g)) for g in G.gens()]
            return self.element_class(self, vals)
        else:
            G = self.group()
            V = self.coefficient_module()
            return self.element_class(self, [V(data) for g in G.gens()])

    def Up_matrix(self):
        dim = self.dimension()
        R = self.coefficient_module().base_ring()
        M = matrix(R, dim, dim, 0)
        for j, cocycle in enumerate(self.gens()):
            # Construct column j of the matrix
            fvals = self.apply_Up(cocycle)
            M.set_column(j, list(vector(fvals)))
        return M

    def apply_hecke_operator(
        self, c, l, hecke_reps=None, group=None, scale=1, use_magma=True, g0=None
    ):
        r"""

        Apply the l-th Hecke operator operator to ``c``.

        TESTS:

        Shapiro's isomorphism is Hecke-equivariant, so the Hecke matrices must
        not depend on whether the group was built with ``use_shapiro``::

            sage: from darmonpoints.sarithgroup import BigArithGroup
            sage: from darmonpoints.cohomology_arithmetic import ArithCoh
            sage: kwargs = dict(base=QQ, grouptype='SL2', outfile='/tmp/darmonpoints.tmp')
            sage: C0 = ArithCoh(BigArithGroup(5, 1, 11, use_shapiro=False, **kwargs))
            sage: C1 = ArithCoh(BigArithGroup(5, 1, 11, use_shapiro=True, **kwargs))
            sage: C0.dimension() == C1.dimension()
            True
            sage: all(C0.hecke_matrix(l, use_magma=False).charpoly()
            ....:     == C1.hecke_matrix(l, use_magma=False).charpoly() for l in [2, 3, 7])
            True

        The Hecke operators commute, and send cocycles to cocycles::

            sage: M2 = C1.hecke_matrix(2, use_magma=False)
            sage: M3 = C1.hecke_matrix(3, use_magma=False)
            sage: M2 * M3 == M3 * M2
            True
            sage: all(C1.apply_hecke_operator(c, 2, use_magma=False).check_cocycle_property()
            ....:     for c in C1.gens())
            True
        """
        # verbose('Entering apply_hecke_operator')
        # Under Shapiro self.group() is the LARGE group, but the cohomology is
        # that of the small one (Shapiro's isomorphism), so the Hecke data has
        # to be the small group's.
        hecke_group = (
            self.S_arithgroup().small_group() if self.use_shapiro() else self.group()
        )
        if hecke_reps is None:
            hecke_reps = hecke_group.get_hecke_reps(l, use_magma=use_magma, g0=g0)
        # verbose('Got hecke reps')
        V = self.coefficient_module()
        padic = not V.base_ring().is_exact()
        group = self.group()
        if padic:
            prec = V.base_ring().precision_cap()
        else:
            prec = None
        R = V.base_ring()
        gammas = group.gens()
        if self.use_shapiro():
            # Under Shapiro the coefficient module is coinduced, and a coinduced
            # element can only be acted on by elements of the S-arithmetic
            # group: the action reduces x_i * g in the amalgam, and
            # `is_in_Gamma0loc` only accepts determinant 1, so a Hecke
            # representative (of determinant l) can never be reduced and the
            # reduction raises instead. The coset bookkeeping therefore has to
            # happen here -- exactly as `apply_Up` already does it -- leaving
            # the representative to act on the inner coefficient module only.
            G = self.S_arithgroup()
            Gn = G.large_group()
            W = V.coefficient_module()
            vals = []
            for gamma in gammas:
                gamma_q = gamma.quaternion_rep
                newval = []
                for xi in G.coset_reps():
                    # x_i * gamma = delta * x_j with delta in the small group,
                    # and the value at the coset x_i is the small-group cocycle
                    # (Shapiro) evaluated at t_g(delta).
                    delta = hecke_group(G.get_coset_ti(set_immutable(xi * gamma_q))[0])
                    newval.append(
                        sum(
                            (
                                g
                                * c.evaluate(
                                    Gn(
                                        hecke_group.get_hecke_ti(
                                            g, delta, l, use_magma, reps=hecke_reps
                                        )
                                    ),
                                    at_identity=True,
                                )
                                for g in hecke_reps
                            ),
                            W(0),
                        )
                    )
                vals.append(V(newval))
            return scale * self(vals)
        if self._trivial_action:
            # The value at gamma_j is the sum over g of the values at the words
            # t_g(gamma_j), that is sum_i N[j][i] c(gamma_i), where N[j][i]
            # counts the occurrences of gamma_i in these words.
            N = self._trivial_hecke_counts(l, hecke_reps, use_magma)
            cvals = c._val
            vals = [sum((m * cvals[i] for i, m in row), V(0)) for row in N]
            return scale * self(vals)
        vals = [V(0) for gamma in gammas]
        # verbose('Calculating action')
        for j, gamma in enumerate(gammas):
            # verbose('generator %s/%s...'%(j+1,len(gammas)))
            for g in hecke_reps:
                vals[j] += g * c.evaluate(
                    group.get_hecke_ti(g, gamma, l, use_magma, reps=hecke_reps)
                )
        return scale * self(vals)

    def _trivial_hecke_counts(self, l, hecke_reps, use_magma):
        r"""
        For the trivial action: the list, for each generator `\gamma_j`, of
        the pairs ``(i, m)`` such that the `l`-th Hecke operator sends a
        cocycle `c` to the cocycle with value `\sum_i m c(\gamma_i)` at
        `\gamma_j` (computed once for each list of representatives).
        """
        try:
            cache = self._trivial_hecke_counts_cache
        except AttributeError:
            cache = self._trivial_hecke_counts_cache = {}
        key = (l, use_magma)
        try:
            reps, N = cache[key]
            if reps is hecke_reps:
                return N
        except KeyError:
            pass
        group = self.group()
        N = []
        for gamma in group.gens():
            counts = defaultdict(int)
            for g in hecke_reps:
                x = group.get_hecke_ti(g, gamma, l, use_magma, reps=hecke_reps)
                if x.parent() is not group:
                    x = group(x)
                for i, m in self._word_letter_counts(x.word_rep):
                    counts[i] += m
            N.append([(i, m) for i, m in sorted(counts.items()) if m != 0])
        cache[key] = (hecke_reps, N)
        return N


class ArithAction(Action):
    r"""
    Encodes de action of an arithmetic group on the distributions module
    """

    def __init__(self, G, M, act=None):
        if act is None:
            self._act = lambda g, v: v.parent().Sigma0()(g) * v
        else:
            self._act = act
        Action.__init__(self, G, M, is_left=True, op=operator.mul)

    def _act_(self, g, v):
        return self._act(g, v)


class BianchiArithAction(Action):
    r"""
    Encodes de action of an arithmetic group on the distributions module
    """

    def __init__(self, G, M):
        Action.__init__(self, G, M, is_left=True, op=operator.mul)

    def _act_(self, g, v):
        V = v.parent()
        prec = V.precision_cap()
        G = g.parent()
        qrep = G.quaternion_to_matrix(g)
        qrep_bar = qrep.apply_map(lambda x: x.trace() - x)
        first, second = qrep.apply_map(G._F_to_local), qrep_bar.apply_map(G._F_to_local)
        return V.Sigma0Squared()(first, second) * v


class CohArbitrary(CohomologyGroup):
    Element = ArithCohElement

    def __init__(self, G, V, action_map=None):
        if action_map is not None:
            action = ArithAction(G, V, action_map)
            V._unset_coercions_used()
            V.register_action(action)
            CohomologyGroup.__init__(self, G, V)
        else:
            CohomologyGroup.__init__(self, G, V)

    def act_by_poly_hecke(self, c, r, f, **kwargs):
        r"""
        Act on the cocycle ``c`` by ``f(T_r)``.

        TESTS:

        The action must be linear in ``f``, in particular in the unit of its
        factorization -- which the two branches below have to account for
        differently::

            sage: from darmonpoints.sarithgroup import BigArithGroup
            sage: from darmonpoints.cohomology_arithmetic import CohArbitrary
            sage: GS = BigArithGroup(5, 1, 11, base=QQ, grouptype='PSL2', use_shapiro=False, outfile='/tmp/darmonpoints.tmp')
            sage: Coh = CohArbitrary(GS.small_group(), ZZ**1)
            sage: c = Coh.gen(0)
            sage: x = QQ['x'].gen()
            sage: Coh.act_by_poly_hecke(c, 2, QQ['x'](1)) == c
            True
            sage: g = x + 1  # single-factor branch
            sage: Coh.act_by_poly_hecke(c, 2, 2*g, use_magma=False) == 2 * Coh.act_by_poly_hecke(c, 2, g, use_magma=False)
            True
            sage: g = (x+1) * (x^2-3)  # recursive branch
            sage: Coh.act_by_poly_hecke(c, 2, 2*g, use_magma=False) == 2 * Coh.act_by_poly_hecke(c, 2, g, use_magma=False)
            True
        """
        if f == 1:
            # NOTE: the answer is the (unchanged) cocycle c, not self, which is
            # the cohomology group that c lives in.
            return c
        facts = f.factor()
        # NOTE the asymmetry between the two branches below: the Horner
        # evaluation runs over the coefficients of f itself, so it already
        # accounts for the unit of the factorization, while the recursive
        # branch only ever multiplies the *monic* irreducible factors and so
        # has to put the unit back by hand.
        if len(facts) == 1:
            verbose("Acting by f = %s and r = %s" % (f.factor(), r))
            x = f.parent().gen()
            V = [ZZ(o) for o in f.coefficients(sparse=False)]
            ans = ZZ(V[-1]) * c
            for ai in reversed(V[:-1]):
                ans = self.apply_hecke_operator(ans, r, **kwargs)
                ans += ZZ(ai) * c
            return ans
        else:
            u = facts.unit()
            f0 = facts[0][0]
            ans = self.act_by_poly_hecke(c, r, f0, **kwargs)
            for _ in range(facts[0][1] - 1):
                ans = self.act_by_poly_hecke(ans, r, f0, **kwargs)
            for f0, e in facts[1:]:
                for _ in range(e):
                    ans = self.act_by_poly_hecke(ans, r, f0, **kwargs)
            return ZZ(u) * ans

    def apply_hecke_operator(
        self,
        c,
        l,
        hecke_reps=None,
        scale=1,
        use_magma=True,
        g0=None,
        as_Up=False,
        hecke_data=None,
    ):
        r"""
        Apply the l-th Hecke operator operator to ``c``.
        """
        group = self.group()
        if hecke_reps is None:
            hecke_reps = group.get_hecke_reps(l, use_magma=use_magma, g0=g0)
        if as_Up:
            l = None
        if hecke_data is None:
            hecke_data = group.get_hecke_data(l, hecke_reps, use_magma=use_magma, g0=g0)
        vals = [
            sum(
                super(ArithCohElement, c).evaluate(
                    hecke_data[(g, gamma.quaternion_rep)], left_act_by=group(g)
                )
                for g in hecke_reps
            )
            for gamma in group.gens()
        ]
        return scale * self(vals)


##=================================================================================


def _accumulate_products(U, products, p, n, depth, scaled, progress_bar=False):
    r"""
    Add to ``U`` the (scaled, if ``scaled``) moment matrices of the products
    ``(a, b, c, d, targets)``, each one to the blocks ``(r0, c0)`` of its
    ``targets`` ``(r0, c0, coeff)``, multiplied by ``coeff``.

    The scaled matrices are computed in parallel (see
    :func:`darmonpoints.moments.moebius_moment_accumulate_scaled_many`), in
    chunks to show the progress.
    """
    from .moments import (
        get_num_threads,
        moebius_moment_accumulate,
        moebius_moment_accumulate_scaled_many,
    )

    bar = _ProgressBar(len(products), "Building Up matrix", progress_bar)
    if scaled:
        chunk = max(16 * get_num_threads(), len(products) // 50, 1)
        for i in range(0, len(products), chunk):
            bar.step(len(products[i : i + chunk]))
            moebius_moment_accumulate_scaled_many(
                U, products[i : i + chunk], p, n, depth
            )
    else:
        for a, b, c, d, targets in products:
            bar.step()
            for r0, c0, coeff in targets:
                moebius_moment_accumulate(U, r0, c0, coeff, a, b, c, d, p, n, depth)
    bar.done()


class ArithCohOverconvergent(ArithCoh):
    def __init__(self, G, base, use_ps_dists=False):
        self._overconvergent = 1
        if use_ps_dists:
            V = OverconvergentDistributions(
                0,
                base=base,
                prec_cap=base.precision_cap(),
                act_on_left=True,
                adjuster=our_adjuster(),
                dettwist=0,
            )  # Darmon convention
            V.Sigma0 = lambda: V._act._Sigma0
        else:
            V = OCVn(base.prime(), 1 + base.precision_cap())
        arith_act = ArithAction(G.small_group(), V)
        V._unset_coercions_used()
        V.register_action(arith_act)
        ArithCoh.__init__(self, G, V, use_ps_dists=use_ps_dists)

    def get_Up_reps_local(self, prec):
        Up_reps = self.S_arithgroup().get_Up_reps()
        if prec is None:
            return Up_reps
        V = self.coefficient_module()
        try:
            V = V.coefficient_module()
        except AttributeError:
            pass
        S0 = V.Sigma0()
        return [S0(self.group().embed(g, prec), check=False) for g in Up_reps]

    def apply_Up(
        self,
        c,
        group=None,
        scale=1,
        times=0,
        progress_bar=False,
        repslocal=None,
        Up_reps=None,
    ):  # one-variable overconvergent
        r"""
        Apply the Up Hecke operator operator to ``c``.
        """
        V = self.coefficient_module()
        R = V.base_ring()
        gammas = self.group().gens()

        if Up_reps is None and repslocal is None and self._Up_fast_path_available():
            ans = self._apply_Up_matrix(c)
            if scale != 1:
                ans *= scale
            return ans

        if Up_reps is None:
            Up_reps = self.S_arithgroup().get_Up_reps()

        if repslocal is None:
            try:
                prec = V.base_ring().precision_cap()
            except AttributeError:
                prec = None
            repslocal = self.get_Up_reps_local(prec)
        i = 0
        assert times == 0
        G = self.S_arithgroup()
        Gn = G.large_group()
        if self.use_shapiro():
            vals = [
                [V.coefficient_module()(0, normalize=False) for xi in G.coset_reps()]
                for gamma in gammas
            ]
            for j, gamma in enumerate(gammas):
                for i, xi in enumerate(G.coset_reps()):
                    delta = Gn(
                        G.get_coset_ti(set_immutable(xi * gamma.quaternion_rep))[0]
                    )
                    vals[j][i] += sum(
                        (
                            sk * c.evaluate(Gn.get_hecke_ti(g, delta), at_identity=True)
                            for sk, g in zip(repslocal, Up_reps)
                        )
                    )
            ans = self([V(o) for o in vals])
        else:  # not shapiro
            Gpn = G.small_group()
            vals = []
            for gamma in gammas:
                vals.append(
                    sum(
                        (
                            sk * c.evaluate(Gpn.get_hecke_ti(g, gamma))
                            for sk, g in zip(repslocal, Up_reps)
                        ),
                        V(0, normalize=False),
                    )
                )
            ans = self(vals)
        if scale != 1:
            ans *= scale
        return ans

    def _Up_fast_path_available(self):
        r"""
        Whether `U_p` can be applied through its precomputed matrix, see
        :meth:`_Up_local_matrix`.
        """
        return (
            isinstance(self.coefficient_module(), OCVn)
            and not self.use_shapiro()
            and not self._trivial_action
            and self._acting_matrix is not None
        )

    def _Up_local_matrix(self, progress_bar=False):
        r"""
        The matrix of `U_p` acting on the values of a cocycle at the generators.

        `U_p` is a linear operator on the space of cocycles, which (in the
        non-Shapiro setting) are determined by their values at the generators
        `\gamma_1, \ldots, \gamma_n` of the group. Writing the cocycle as
        the column vector of the moments of these values, `U_p` acts through
        the block matrix whose `(j, i)` block is

        .. MATH::

            \sum_k s_k \cdot \partial_i(t_{k,j}),

        where `t_{k,j}` = ``get_hecke_ti(g_k, gamma_j)``, `s_k` is the local
        image of the `k`-th `U_p` representative and `\partial_i` is the
        `i`-th Fox derivative, evaluated in the action on the moments.

        The matrix (over `\ZZ`, with entries reduced modulo `p^N`) is computed
        once and cached, so that iterating `U_p` (as in :meth:`improve`)
        costs one matrix-vector product per iteration, instead of evaluating
        the cocycle at `(p+1) n` words each time.

        Each term `s_k \cdot h` (for a monomial `h` of a Fox derivative) is the
        moment matrix of the product `s_k h` of `2 \times 2` matrices, which
        agrees with the product of the moment matrices modulo the filtration
        of overconvergent distributions (the moment `i` is only meaningful
        modulo `p^{N - i}`), and is much cheaper: `O(N^2)` instead of `O(N^3)`
        operations. Row `i` of the matrix is computed modulo `p^{N - i}`.

        If ``progress_bar`` is ``True``, show the progress of the construction
        (which is the most expensive part of :meth:`improve` at high
        precision).
        """
        try:
            return self._Up_local_matrix_cache
        except AttributeError:
            pass
        self._Up_scaled = False
        try:
            U = self._Up_local_matrix_filtration(scaled=True, progress_bar=progress_bar)
            self._Up_scaled = True
        except ValueError:
            # The products s_k h do not satisfy the divisibility conditions
            # of the scaled matrix
            try:
                U = self._Up_local_matrix_filtration(
                    scaled=False, progress_bar=progress_bar
                )
            except (ImportError, ZeroDivisionError):
                U = self._Up_local_matrix_exact(progress_bar=progress_bar)
        except (ImportError, ZeroDivisionError):
            U = self._Up_local_matrix_exact(progress_bar=progress_bar)
        self._Up_local_matrix_cache = U
        return U

    def _Up_local_matrix_filtration(self, scaled=True, progress_bar=False):
        r"""
        The matrix of :meth:`_Up_local_matrix`, computed with the moment
        matrices of the products `s_k h` (see there).

        If ``scaled`` is ``True``, return instead the matrix `U'` such that
        `U = U' \cdot \mathrm{diag}(p^{m'})` (the column of the moment `m'` of
        `U` is divisible by `p^{m'}`, since `\det(s_k h)` has valuation 1),
        whose entry in the rows of the moment `m` and the columns of the moment
        `m'` is only needed modulo `p^{N - m - m'}`, and vanishes if
        `m + m' \geq N`. This has about a sixth of the digits of `U`. It is
        applied with :func:`darmonpoints.moments.scaled_matvec`.
        """
        from .moments import reduce_scaled_matrix

        V = self.coefficient_module()
        G = self.group()
        Gpn = self.S_arithgroup().small_group()
        depth = V._depth
        n = depth - 1
        N = V._pN
        p = V._p
        Up_reps = self.S_arithgroup().get_Up_reps()
        repslocal = self.get_Up_reps_local(V.base_ring().precision_cap())
        local_s = [sk.matrix() for sk in repslocal]
        gens = G.gens()
        ngens = len(gens)
        U = matrix(ZZ, ngens * depth, ngens * depth)
        # The same product s_k h appears in several blocks: collect the
        # coefficients first, and compute each moment matrix once.
        contributions = {}
        for j, gamma in enumerate(gens):
            for k, g in enumerate(Up_reps):
                x = Gpn.get_hecke_ti(g, gamma)
                if x.parent() is not G:
                    x = G(x)
                fgrad = self.fox_gradient(tuple(x.word_rep))
                for i, A in enumerate(fgrad):
                    for h, coeff in A.monomial_coefficients(copy=False).items():
                        targets = contributions.setdefault((k, h), {})
                        targets[j, i] = targets.get((j, i), 0) + coeff
        products = []
        for (k, h), targets in contributions.items():
            targets = [
                (j * depth, i * depth, c) for (j, i), c in targets.items() if c != 0
            ]
            if targets:
                abcd = tuple(ZZ(o) % N for o in (local_s[k] * h.matrix()).list())
                products.append(abcd + (targets,))
        _accumulate_products(U, products, p, n, depth, scaled, progress_bar)
        if scaled:
            reduce_scaled_matrix(U, p, n, depth)
            return U
        return U % N

    def _Up_local_matrix_exact(self, progress_bar=False):
        r"""
        The matrix of :meth:`_Up_local_matrix`, computed exactly modulo `p^N`
        with products of moment matrices.
        """
        V = self.coefficient_module()
        G = self.group()
        Gpn = self.S_arithgroup().small_group()
        depth = V._depth
        N = V._pN
        Up_reps = self.S_arithgroup().get_Up_reps()
        repslocal = self.get_Up_reps_local(V.base_ring().precision_cap())
        local_mats = [V.acting_matrix(sk, depth) for sk in repslocal]
        ngens = len(G.gens())
        rows = []
        bar = _ProgressBar(ngens, "Building Up matrix", progress_bar)
        for gamma in G.gens():
            bar.step()
            blocks = [None] * ngens
            for Pk, g in zip(local_mats, Up_reps):
                x = Gpn.get_hecke_ti(g, gamma)
                if x.parent() is not G:
                    x = G(x)
                fgrad = self.fox_gradient(tuple(x.word_rep))
                for i, A in enumerate(fgrad):
                    if A.is_zero():
                        continue
                    term = (Pk * self.GA_to_local(A)) % N
                    blocks[i] = term if blocks[i] is None else blocks[i] + term
            rows.append(
                [matrix(ZZ, depth, depth, 0) if b is None else b % N for b in blocks]
            )
        bar.done()
        return block_matrix(ZZ, rows, subdivide=False)

    def _apply_Up_matrix(self, c):
        r"""
        Apply `U_p` to ``c`` using :meth:`_Up_local_matrix`.

        TESTS:

        The result agrees with the evaluation of ``c`` at the Hecke words,
        modulo the filtration of overconvergent distributions (the moment `m`
        is meaningful modulo `p^{N - m}`)::

            sage: from darmonpoints.sarithgroup import BigArithGroup
            sage: from darmonpoints.cohomology_arithmetic import ArithCoh, get_overconvergent_class_quaternionic, get_cocycle_from_elliptic_curve
            sage: G = BigArithGroup(13, 6, 1, base=QQ, use_shapiro=False, outfile='/tmp/darmonpoints.tmp')
            sage: Coh = ArithCoh(G)
            sage: phiE = get_cocycle_from_elliptic_curve(Coh, EllipticCurve('78a1'), sign=1)
            sage: Phi = get_overconvergent_class_quaternionic(13, phiE, G, 10, 1, 1, progress_bar=False)
            sage: CohOC = Phi.parent()
            sage: CohOC._Up_fast_path_available()
            True
            sage: Up_reps = G.get_Up_reps()
            sage: Phi1 = CohOC.apply_Up(Phi)
            sage: Phi2 = CohOC.apply_Up(Phi, Up_reps=Up_reps)
            sage: n = CohOC.coefficient_module()._depth - 1
            sage: all(((u - v)._val[m, 0].lift()) % 13^(n - m) == 0
            ....:     for u, v in zip(Phi1.values(), Phi2.values()) for m in range(n))
            True
        """
        V = self.coefficient_module()
        depth = V._depth
        N = V._pN
        w = block_matrix(ZZ, [[o._val.lift()] for o in c.values()], subdivide=False)
        U = self._Up_local_matrix()
        if self._Up_scaled:
            from .moments import scaled_matvec

            Uw = scaled_matvec(U, w, V._p, depth - 1, depth)
        else:
            Uw = (U * w) % N
        R = V._R
        vals = [
            V.element_class(
                V, Matrix(R, depth, 1, Uw.submatrix(i, 0, depth, 1).list()), check=False
            )
            for i in range(0, Uw.nrows(), depth)
        ]
        return self(vals)

    def _improve_scaled(self, Phi, sign):
        r"""
        Same as :meth:`improve`, with the scaled matrix of `U_p` (see
        :meth:`_Up_local_matrix_filtration`), iterating on the differences.

        The lift is the limit of `h_{k+1} = a_p U_p h_k` (`a_p = \pm 1`), and
        `h_{k+1} - h_k = (a_p U_p)^k (h_1 - h_0)` gains one `p`-adic digit at
        each step. Once it is divisible by `p^v`, only the moments `m < N - v`
        matter, modulo `p^{N - v - m}`, so the products get cheaper as the
        iteration goes on. The result agrees with :meth:`improve` modulo the
        filtration of overconvergent distributions.

        Returns ``None`` (without modifying ``Phi``) if the differences do not
        converge, so that :meth:`improve` falls back to the plain iteration.
        """
        from .moments import (
            divexact_inplace,
            filtration_valuation,
            reduce_scaled_matrix,
            scaled_matvec,
        )

        V = self.coefficient_module()
        depth = V._depth
        n = depth - 1
        p = V._p
        N = V._pN
        eps = 1 if sign is None else ZZ(sign)
        if eps not in (1, -1):
            return None
        Umat = self._Up_local_matrix()
        h = block_matrix(ZZ, [[o._val.lift()] for o in Phi.values()], subdivide=False)
        d = eps * scaled_matvec(Umat, h, p, n, depth) - h
        h = h + d
        old_v = -1
        stalled = 0
        # As v grows, the entries of the matrix are only needed modulo smaller
        # powers of p: reduce it (in place) from time to time.
        reduced_to = n
        while True:
            v = filtration_valuation(d, p, n, depth)
            if v >= n:
                break
            if 8 * (reduced_to - (n - v)) >= n:
                reduce_scaled_matrix(Umat, p, n - v, depth)
                reduced_to = n - v
            if v <= old_v:
                stalled += 1
                if stalled > 3:
                    if reduced_to < n:
                        del self._Up_local_matrix_cache
                    return None
            else:
                stalled = 0
            old_v = v
            if v > 0:
                divexact_inplace(d, p**v)
            d = scaled_matvec(Umat, d, p, n - v, depth)
            if eps != 1:
                d = -d
            if v > 0:
                d = p**v * d
            h += d
        if reduced_to < n:
            # The cached matrix has lost precision: compute it again if needed
            del self._Up_local_matrix_cache
        h = h % N
        R = V._R
        vals = [
            V.element_class(
                V, Matrix(R, depth, 1, h.submatrix(i, 0, depth, 1).list()), check=False
            )
            for i in range(0, h.nrows(), depth)
        ]
        ans = self(vals)
        Phi._val = ans._val
        return ans

    def improve(
        self, Phi, prec=None, sign=None, progress_bar=False, check_convergence=False
    ):
        r"""

        Repeatedly applies U_p. Used in lifting theorems: 'improves' the precision of
        an overconvergent lift.

        (Applies Greenberg's lifting idea; see his paper in Israel J. Math.)

        """
        U = self.coefficient_module()
        group = self.group()
        if prec is None:
            prec = U.base_ring().precision_cap()
        assert prec is not None
        if self._Up_fast_path_available():
            self._Up_local_matrix(progress_bar=progress_bar)
            if self._Up_scaled:
                ans = self._improve_scaled(Phi, sign)
                if ans is not None:
                    return ans
        repslocal = self.get_Up_reps_local(prec)

        h2 = self.apply_Up(Phi, group=group, scale=1, times=0, progress_bar=False)
        if progress_bar:
            update_progress(float(0) / float(prec), "f|Up")
        else:
            verbose("Applied Up once")

        h2 = self.apply_Up(h2, group=group, scale=1, times=0, progress_bar=False)
        ii = 0
        try:
            current_val = min(
                [
                    (u - v).valuation()
                    for u, v in zip(
                        [o for w in h2.values() for o in w.values()],
                        [o for w in Phi.values() for o in w.values()],
                    )
                ]
            )
        except AttributeError:
            current_val = min(
                [(u - v).valuation() for u, v in zip(h2.values(), Phi.values())]
            )
        if progress_bar:
            update_progress(float(current_val) / float(prec), "f|Up")
        else:
            verbose("Applied Up twice")
        old_val = current_val - 1
        while current_val < prec and current_val > old_val:
            h1 = h2
            old_val = current_val
            ii += 2
            h2 = self.apply_Up(h1, group=group, scale=1, times=0, progress_bar=False)
            if progress_bar:
                update_progress(float(current_val) / float(prec), "f|Up")
            else:
                verbose("Applied Up %s times (val = %s)" % (ii + 1, current_val))
            h2 = self.apply_Up(h2, group=group, scale=1, times=0, progress_bar=False)
            if check_convergence:
                try:
                    current_val = min(
                        [(u - v).valuation() for u, v in zip(h2.values(), h1.values())]
                    )
                except AttributeError:
                    current_val = min(
                        [
                            (u - v).valuation()
                            for u, v in zip(
                                [o for w in h2.values() for o in w.values()],
                                [o for w in h1.values() for o in w.values()],
                            )
                        ]
                    )

                if ii == 2 and current_val <= old_val:
                    raise RuntimeError("Not converging, maybe ap sign is wrong?")
            else:
                current_val = ii
            if progress_bar and ii + 1 <= prec:
                update_progress(float(current_val) / float(prec), "f|Up")
            else:
                verbose("Applied Up %s times (val = %s)" % (ii + 2, current_val))
        Phi._val = h2._val
        if progress_bar and current_val < 1:
            update_progress(1.0, "f|Up")
        return h2

    def get_Lseries_term(self, phi, n, cov=None):
        r"""
        Return the `n`-th coefficient of the `p`-adic `L`-series attached to an
        element phi of H^1(G,D): One-variable case.

        Input:
            - phi, an ArithCohElement object, representing a cohomology class
                in the underlying group self;

            - n an integer;

            - cov, a set of representing matrices for the U_p operator.

        Outputs:
            a p-adic number, the coefficient of z^n in the p-adic L-series
            attached to phi. This will give the series attached to the identity
            component in weight space; in the notation of Masdeu-Palvannan-Williams,
            this is the power series L_p(mu,id,z), mu the p-adic L-function of phi.

        """
        ## Perhaps we've already computed this. If we have, then return it
        if n in phi._Lseries_coefficients:
            return phi._Lseries_coefficients[n]
        else:
            ## We need to compute this for the first time
            G = self.S_arithgroup()  ## G = Gamma
            F = G.base_field()
            p = G.prime()  ## underlying prime
            ap = phi["sign_ap"]
            pi = self.P_gen

            ## Specify a topological generator of 1 + pZp: used in computation of log coeffs
            if p == 2:
                gamma = 1 + 4
            else:
                gamma = 1 + p

            K = self.coefficient_module().base_ring()  ## p-adic ring
            precision = K.precision_cap()

            ## Initialise power series ring, where output will be valued
            S = K[["z"]]
            z = S.gen()
            M = precision

            ## Compute the coefficients c_j^(n)
            if n == 0:
                precision = M
                lb_n = [1] + [0 for a in range(M - 1)]
            else:
                lb_n = log_gamma_binomial(
                    p, gamma, n, 2 * M
                )  ## p, top gen, target, 2* precision
                if precision is None:  ## compute precision automatically
                    precision = min(
                        [j + lb_n[j].valuation(p) for j in range(M, len(lb_n))]
                    )
                lb_n = [lb_n[a] for a in range(M)]

            ## Find U_p representatives, if necessary
            if cov is None:
                U_P_reps = G.get_Up_reps()
                ## Write down matrices for U_p operator: exclude the rep that
                ## corr. to the open not in Zp*
                cov = U_P_reps[1:]

            dn = 0  ## Initialise output to 0

            ## Range over all remaining reps of the U_p operator, and add the relevant integral
            ## To add twists by psi: only need to add psi_P(aa) to the sum for f
            for h in cov:
                alpha = h[0, 1] / h[1, 1]  ## If h = (p, a; 0, 1), this is a
                aa = K.teichmuller(alpha)  ## compute Teich lift of alpha
                f = sum(lj * (1 / aa * z - 1) ** j for j, lj in enumerate(lb_n))
                dn += phi.BI(h, None).evaluate_at_poly(f)
            ## Store in dictionary of L_p series coefficients
            phi._Lseries_coefficients[n] = dn.add_bigoh(precision)
            return phi._Lseries_coefficients[n]


class ArithCohBianchi(ArithCoh):
    def __init__(self, G, base, use_ps_dists=False, adjuster=None):
        self._overconvergent = 2
        if adjuster is None:
            adjuster = left_ps_adjuster()
        V = BianchiDistributions(
            base.prime(), 1 + base.precision_cap(), act_on_left=True, adjuster=adjuster
        )
        arith_act = BianchiArithAction(G.small_group(), V)
        V._unset_coercions_used()
        V.register_action(arith_act)
        self.P_gen = None
        self.Pbar_gen = None
        ArithCoh.__init__(self, G, V, use_ps_dists=use_ps_dists)

    @cached_method
    def get_Up_reps_local(self, prec, pi, pi_bar):
        Up_reps, Up_reps_bar = self.S_arithgroup().get_Up_reps_bianchi(pi, pi_bar)
        if prec is None:
            return Up_reps, Up_reps_bar
        V = self.coefficient_module()
        try:
            V = V.coefficient_module()
        except AttributeError:
            pass
        S0 = V.Sigma0Squared()
        try:
            emb0, emb1 = self.S_arithgroup().embeddings()
        except AttributeError:
            conj = lambda m: m.parent()([o.trace() - o for o in list(m)])
            emb0 = lambda x, prec: self.group().embed(x, prec)
            emb1 = lambda x, prec: self.group().embed(conj(x), prec)

        ans0 = [S0(emb0(g, prec), emb1(g, prec)) for g in Up_reps]
        ans1 = [S0(emb0(gbar, prec), emb1(gbar, prec)) for gbar in Up_reps_bar]
        return ans0, ans1

    def apply_Up1(self, c, group=None, scale=1, progress_bar=False):  # bianchi
        V = self.coefficient_module()
        R = V.base_ring()
        gammas = self.group().gens()
        pi, pi_bar = self.P_gen, self.Pbar_gen

        Up_reps, Up_reps_bar = self.S_arithgroup().get_Up_reps_bianchi(pi, pi_bar)

        try:
            prec = V.base_ring().precision_cap()
        except AttributeError:
            prec = None
        repslocal, repslocal_bar = self.get_Up_reps_local(prec, pi, pi_bar)

        G = self.S_arithgroup()
        Gpn = G.small_group()
        i = 0
        try:
            emb0, emb1 = self.S_arithgroup().embeddings()
        except AttributeError:
            conj = lambda m: m.parent()([o.trace() - o for o in list(m)])
            emb0 = lambda x, prec: self.group().embed(x, prec)
            emb1 = lambda x, prec: self.group().embed(conj(x), prec)

        input_vec = []
        for j, gamma in enumerate(gammas):
            input_vec.append(
                (
                    [
                        (
                            sk,
                            Gpn.get_hecke_ti(
                                g, gamma, reps=tuple(Up_reps), embedding=emb0
                            ),
                        )
                        for sk, g in zip(repslocal, Up_reps)
                    ],
                    c,
                    j,
                )
            )

        vals = [V(0, normalize=False) for gamma in gammas]
        pb_fraction = QQ(1) / (2 * len(repslocal) * len(input_vec))
        progress = 0
        for lst, c, j in input_vec:
            outp = V(0, normalize=False)
            for sk, tt in lst:
                progress += pb_fraction
                outp += sk * c.evaluate(tt)
                if progress_bar:
                    update_progress(
                        float(progress),
                        "Up action (%s)" % (2 * len(repslocal) * len(input_vec)),
                    )
            vals[j] += outp
        ans = self(vals)
        if scale != 1:
            ans = scale * ans
        return ans

    def apply_Up2(self, c, group=None, scale=1, progress_bar=False):  # bianchi
        V = self.coefficient_module()
        R = V.base_ring()
        gammas = self.group().gens()
        pi, pi_bar = self.P_gen, self.Pbar_gen

        Up_reps, Up_reps_bar = self.S_arithgroup().get_Up_reps_bianchi(pi, pi_bar)

        try:
            prec = V.base_ring().precision_cap()
        except AttributeError:
            prec = None
        repslocal, repslocal_bar = self.get_Up_reps_local(prec, pi, pi_bar)

        G = self.S_arithgroup()
        Gpn = G.small_group()
        i = 0
        try:
            emb0, emb1 = self.S_arithgroup().embeddings()
        except AttributeError:
            conj = lambda m: m.parent()([o.trace() - o for o in list(m)])
            emb0 = lambda x, prec: self.group().embed(x, prec)
            emb1 = lambda x, prec: self.group().embed(conj(x), prec)

        input_vec = []
        for j, gamma in enumerate(gammas):
            input_vec.append(
                (
                    [
                        (
                            sk,
                            Gpn.get_hecke_ti(
                                g, gamma, reps=tuple(Up_reps_bar), embedding=emb0
                            ),
                        )
                        for sk, g in zip(repslocal_bar, Up_reps_bar)
                    ],
                    c,
                    j,
                )
            )

        vals = [V(0, normalize=False) for gamma in gammas]
        pb_fraction = QQ(1) / (2 * len(repslocal_bar) * len(input_vec))
        progress = 0
        for lst, c, j in input_vec:
            outp = V(0, normalize=False)
            for sk, tt in lst:
                progress += pb_fraction
                outp += sk * c.evaluate(tt)
                if progress_bar:
                    update_progress(
                        float(progress),
                        "Up action (%s)" % (2 * len(repslocal_bar) * len(input_vec)),
                    )
            vals[j] += outp
        ans = self(vals)
        if scale != 1:
            ans = scale * ans
        return ans

    def apply_Up(self, c, group=None, scale=1, progress_bar=False):  # bianchi
        V = self.coefficient_module()
        R = V.base_ring()
        gammas = self.group().gens()
        pi, pi_bar = self.P_gen, self.Pbar_gen

        Up_reps, Up_reps_bar = self.S_arithgroup().get_Up_reps_bianchi(pi, pi_bar)

        try:
            prec = V.base_ring().precision_cap()
        except AttributeError:
            prec = None
        repslocal, repslocal_bar = self.get_Up_reps_local(prec, pi, pi_bar)

        G = self.S_arithgroup()
        Gpn = G.small_group()
        i = 0
        try:
            emb0, emb1 = self.S_arithgroup().embeddings()
        except AttributeError:
            conj = lambda m: m.parent()([o.trace() - o for o in list(m)])
            emb0 = lambda x, prec: self.group.embed(x, prec)
            emb1 = lambda x, prec: self.group.embed(conj(x), prec)

        input_vec = []
        for j, gamma in enumerate(gammas):
            input_vec.append(
                (
                    [
                        (
                            sk,
                            Gpn.get_hecke_ti(
                                g, gamma, reps=tuple(Up_reps), embedding=emb0
                            ),
                        )
                        for sk, g in zip(repslocal, Up_reps)
                    ],
                    c,
                    j,
                )
            )

        vals = [V(0, normalize=False) for gamma in gammas]
        pb_fraction = QQ(1) / (2 * len(repslocal) * len(input_vec))
        progress = 0
        for lst, c, j in input_vec:
            outp = V(0, normalize=False)
            for sk, tt in lst:
                progress += pb_fraction
                outp += sk * c.evaluate(tt)
                if progress_bar:
                    update_progress(
                        float(progress),
                        "Up action (%s)" % (2 * len(repslocal) * len(input_vec)),
                    )
            vals[j] += outp
        ans = self(vals)
        c = ans
        input_vec = []
        for j, gamma in enumerate(gammas):
            input_vec.append(
                (
                    [
                        (
                            sk,
                            Gpn.get_hecke_ti(
                                g, gamma, reps=tuple(Up_reps_bar), embedding=emb1
                            ),
                        )
                        for sk, g in zip(repslocal_bar, Up_reps_bar)
                    ],
                    c,
                    j,
                )
            )

        vals = [V(0, normalize=False) for gamma in gammas]
        for lst, c, j in input_vec:
            outp = V(0, normalize=False)
            for sk, tt in lst:
                progress += pb_fraction
                outp += sk * c.evaluate(tt)
                if progress_bar:
                    update_progress(
                        float(progress),
                        "Up action (%s)" % (2 * len(repslocal) * len(input_vec)),
                    )
            vals[j] += outp
        ans = self(vals)

        if scale != 1:
            ans = scale * ans
        return ans

    def _truncate_to_block(self, c, K, masses):
        r"""
        The class with the values of ``c`` restricted to the moments x^i y^j
        with i, j < K (the others are set to zero), modulo p^K, and with the
        total masses (the moment (0, 0)) equal to ``masses``.
        """
        V = self.coefficient_module()
        depth, pK = V._depth, V._p**K
        vals = []
        for v, mass in zip(c.values(), masses):
            m = v._moments
            new = matrix(ZZ, depth * depth, 1)
            for j in range(K):
                for i in range(K):
                    new[j * depth + i, 0] = ZZ(m[j * depth + i, 0]) % pK
            new[0, 0] = mass
            vals.append(V(new))
        return self(vals)

    def improve(
        self,
        Phi,
        prec=None,
        sign=None,
        progress_bar=False,
        growing=True,
        apply_Up=None,
    ):
        r"""

        Repeatedly applies U_p. Used in lifting theorems: 'improves' the precision of
        an overconvergent lift.

        (Applies the Bianchi version of Greenberg's lifting idea)

        INPUT:

        - ``growing`` -- (default: True) work in the first steps with fewer
          moments and a smaller precision. The step n of the iteration only
          determines the class modulo the filtration step n + 2, so it can be
          computed with the moments x^i y^j for i, j < K = n + 2 modulo p^K
          (see ``BianchiDistributions.working_size``). This reduces the
          cost of the iteration by about a factor 4. It assumes that ``Phi``
          is an eigenclass of ``sign * U`` with eigenvalue one, whose total
          masses are then preserved by every step; this is checked.

        - ``apply_Up`` -- a function that applies ``sign`` times U_p to a class
          (by default, ``self.apply_Up``); this is for parallel versions.

        """
        U = self.coefficient_module()
        group = self.group()
        if prec is None:
            prec = U.base_ring().precision_cap()
        assert prec is not None

        pi, pi_bar = self.P_gen, self.Pbar_gen
        p = pi.norm()

        if apply_Up is None:
            apply_Up = lambda c: self.apply_Up(
                c, group=group, scale=sign, progress_bar=progress_bar
            )

        grown = False
        if growing and hasattr(U, "working_size"):
            grown = True
            masses = [ZZ(v._moments[0, 0]) for v in Phi.values()]
            h = Phi
            for K in range(2, U._depth):
                h = self._truncate_to_block(h, K, masses)
                with U.working_size(K):
                    h = apply_Up(h)
                new_masses = [ZZ(v._moments[0, 0]) for v in h.values()]
                if any((a - b) % U._p**K != 0 for a, b in zip(new_masses, masses)):
                    raise RuntimeError(
                        "The total masses are not preserved by U_p: Phi is not an eigenclass of sign * U_p"
                    )
                verbose("Applied Up at working size %s" % K)
            Phi = h

        h2 = apply_Up(Phi)

        if progress_bar:
            update_progress(float(0) / float(prec), "f|Up")
        else:
            verbose("Applied Up once")

        ii = 0
        current_val = min(
            [(u - v).valuation() for u, v in zip(h2.values(), Phi.values())]
        )
        if progress_bar:
            update_progress(float(current_val) / float(prec), "f|Up")
        else:
            verbose("Applied Up once")
        old_val = current_val - 1
        # After the growing steps the class is already close to the fixed point,
        # so there is no need to force three more steps.
        while ii < (0 if grown else 3) or (
            current_val < prec and current_val > old_val
        ):
            h1 = h2
            old_val = current_val
            ii += 1
            h2 = apply_Up(h1)

            if progress_bar:
                update_progress(float(current_val) / float(prec), "f|Up")
            current_val = min(
                [(u - v).valuation() for u, v in zip(h2.values(), h1.values())]
            )
            # (once the target precision is reached the distance stops growing)
            if ii == 2 and current_val <= old_val and current_val < prec:
                raise RuntimeError("Not converging, maybe ap sign is wrong?")
            if progress_bar and ii + 1 <= prec:
                update_progress(float(current_val) / float(prec), "f|Up")
            verbose("Applied Up %s times (val = %s)" % (ii + 1, current_val))
        Phi._val = h2._val
        if progress_bar and current_val < 1:
            update_progress(1.0, "f|Up")
        return h2

    def get_Lseries_term(self, phi, n, cov=None):
        r"""
        Return the `n`-th coefficient of the `p`-adic `L`-series attached to an
        element phi of H^1(G,D): Bianchi case.

        Input:
            - phi, an ArithCohElement object, representing a cohomology class
                in the underlying group self;

            - n, a tuple (r,s) of ints;

            - cov, a set of representing matrices for the U_pi and U_pibar operators.

        Outputs:
            a p-adic number, the coefficient of z^r * w^s in the p-adic L-series
            attached to phi. This will give the series attached to the identity
            component in weight space; in the notation of Masdeu-Palvannan-Williams,
            this is the power series L_p(mu,id,z,w), mu the p-adic L-function of phi.

        """
        ## Perhaps we've already computed this. If we have, then return it
        if n in phi._Lseries_coefficients:
            return phi._Lseries_coefficients[n]
        else:
            ## We need to compute this for the first time
            r, s = n  ## specify indices
            G = self.S_arithgroup()  ## G = Gamma
            F = G.base_field()
            p = G.prime()  ## underlying prime
            pi, pibar = self.P_gen, self.Pbar_gen
            ap = phi["sign_ap"]

            ## Specify a topological generator of 1 + pZp: used in computation of log coeffs
            if p == 2:
                gamma = 1 + 4
            else:
                gamma = 1 + p

            K = self.coefficient_module().base_ring()  ## p-adic ring
            precision = K.precision_cap()

            ## Initialise 2-var power series ring, where output will be valued
            S = K[["z", "w"]]
            z, w = S.gens()
            M = precision

            ## Compute the coefficients c_j^(r)
            if r == 0:
                precision = M
                lb_r = [1] + [0 for a in range(M - 1)]
            else:
                lb_r = log_gamma_binomial(
                    p, gamma, r, 2 * M
                )  ## p, top gen, target, 2* precision
                if precision is None:  ## compute precision automatically
                    precision = min(
                        [j + lb_r[j].valuation(p) for j in range(M, len(lb_r))]
                    )
                lb_r = [lb_r[a] for a in range(M)]

            ## Compute the coefficients c_j^(s)
            if s == 0:
                precision = M
                lb_s = [1] + [0 for a in range(M - 1)]
            else:
                lb_s = log_gamma_binomial(
                    p, gamma, s, 2 * M
                )  ## p, top gen, target, 2* precision
                if precision is None:  ## compute precision automatically
                    precision = min(
                        [j + lb_s[j].valuation(p) for j in range(M, len(lb_s))]
                    )
                lb_s = [lb_s[a] for a in range(M)]

            ## Find U_p representatives, if necessary
            if cov is None:
                U_P_reps, U_Pbar_reps = G.get_Up_reps_Bianchi(pi, pibar)
                ## Write down matrices for U_p operator: exclude all reps that
                ## corr. to opens not in Zp* x Zp*
                cov = [A * B for A in U_P_reps[1:] for B in U_Pbar_reps[1:]]

            dn = 0  ## Initialise output to 0

            ## Range over all remaining reps of the U_p operator, and add the relevant integral
            ## To add twists by psi: only need to add psi_P(aa), psi_Pbar(bb) to the sum for f
            for h in cov:
                alpha = h[0, 1] / h[1, 1]  ## If h = (p, a; 0, 1), this is a
                aa = K.teichmuller(
                    F.residue_field(pi)
                )  ## compute Teich lift of alpha mod P
                bb = K.teichmuller(
                    F.residue_field(pibar)
                )  ## compute lift of alpha mod Pbar
                f = sum(
                    lj * lk * (1 / aa * z - 1) ** j * (1 / bb * w - 1) ** k
                    for j, lj in enumerate(lb_r)
                    for k, lk in enumerate(lb_s)
                )
                dn += phi.BI(h, None).evaluate_at_poly(f)
            ## Store in dictionary of L_p series coefficients
            phi._Lseries_coefficients[n] = dn.add_bigoh(precision)
            return phi._Lseries_coefficients[n]


def get_dedekind_rademacher_cocycle(Coh):
    vals = []
    p = Coh.S_arithgroup().prime()
    V = Coh.coefficient_module()
    for gamma in Coh.group().gens():
        a, b, c, d = gamma.quaternion_rep.list()
        if c == 0:
            vals.append(V([(p - 1) * b / d]))
        else:
            c = ZZ(c)
            if c > 0:
                vals.append(
                    V(
                        [
                            (p - 1) * (a + d) / c
                            + 12 * (dedekind_sum(a, c) - dedekind_sum(a, ZZ(c // p)))
                        ]
                    )
                )
            else:
                vals.append(
                    V(
                        [
                            (p - 1) * (a + d) / c
                            - 12 * (dedekind_sum(a, -c) - dedekind_sum(a, -ZZ(c // p)))
                        ]
                    )
                )
    return Coh(vals)


def get_cocycle_from_elliptic_curve(Coh, E, sign=1, use_magma=True, **kwargs):
    kwargs["bad_locus"] = E.conductor()
    if sign == 0:
        return get_cocycle_from_elliptic_curve(
            Coh, E, 1, use_magma, **kwargs
        ) + get_cocycle_from_elliptic_curve(Coh, E, -1, use_magma, **kwargs)
    if sign not in [1, -1]:
        raise NotImplementedError
    F = E.base_ring()
    if F == QQ:
        F = NumberField(polygen(QQ), names="a")
        E = E.change_ring(F)

    def getap(Q):
        return ZZ(Q.norm() + 1 - E.reduction(Q).count_points())

    return get_rational_cocycle_from_ap(
        Coh, getap, sign=sign, use_magma=use_magma, **kwargs
    )


def get_rational_cocycle_from_ap(Coh, getap, sign=1, use_magma=True, **kwargs):
    r"""
    The cocycle with Hecke eigenvalues ``getap(q)`` at the good primes and
    sign ``sign`` at infinity: the integral generator of the intersection of
    the kernels of `T_\infty - \mathrm{sign}` and `T_q - a_q`, for
    increasing primes `q` until it has dimension one.

    A prime whose Hecke matrix cannot be computed (``RuntimeError``) is
    skipped, but not when Magma is needed and forbidden
    (:class:`darmonpoints.arithgroup_io.MagmaForbiddenError`): then every
    prime would be skipped and the loop would never end.

    TESTS::

        sage: from darmonpoints.sarithgroup import BigArithGroup
        sage: from darmonpoints.cohomology_arithmetic import ArithCoh, get_rational_cocycle_from_ap
        sage: from darmonpoints.arithgroup_io import MagmaForbiddenError
        sage: G = BigArithGroup(5, 6, 1, base=QQ, use_shapiro=False, outfile='/tmp/darmonpoints.tmp')
        sage: Coh = ArithCoh(G)
        sage: def hm(l, use_magma=True, g0=None):
        ....:     if l == oo:
        ....:         return matrix(QQ, Coh.dimension(), Coh.dimension(), 1)
        ....:     raise MagmaForbiddenError("Magma is needed here")
        sage: Coh.hecke_matrix = hm
        sage: get_rational_cocycle_from_ap(Coh, lambda q: 0)
        Traceback (most recent call last):
        ...
        darmonpoints.arithgroup_io.MagmaForbiddenError: Magma is needed here
    """
    F = Coh.group().base_ring()
    if F.signature()[1] == 0 or (
        F.signature() == (0, 1) and "G" not in Coh.group()._grouptype
    ):
        K = (Coh.hecke_matrix(oo).transpose() - sign).kernel().change_ring(QQ)
    else:
        K = Matrix(QQ, Coh.dimension(), Coh.dimension(), 0).kernel()

    bad_locus = kwargs.get("bad_locus", None)
    if bad_locus is None:
        disc = Coh.S_arithgroup().Gpn.order_discriminant()
    else:
        disc = bad_locus

    if F == QQ:
        F = NumberField(polygen(QQ), names="a")
    q = ZZ(1)
    g0 = None
    while K.dimension() > 1:
        q = q.next_prime()
        for qq, e in F.ideal(q).factor():
            if ZZ(qq.norm()).is_prime() and not qq.divides(F.ideal(disc)):
                try:
                    ap = getap(qq)
                except (ValueError, ArithmeticError):
                    continue
                try:
                    K1 = (
                        Coh.hecke_matrix(
                            qq.gens_reduced()[0], g0=g0, use_magma=use_magma
                        ).transpose()
                        - ap
                    ).kernel()
                except MagmaForbiddenError:
                    # A RuntimeError, but skipping it would skip every prime
                    # and never end: call with use_magma=False instead
                    raise
                except RuntimeError:
                    continue
                K = K.intersection(K1)
    if K.dimension() != 1:
        raise ValueError("Group does not have the required system of eigenvalues")

    col = [ZZ(o) for o in (K.denominator() * K.matrix()).list()]
    return sum([a * Coh.gen(i) for i, a in enumerate(col) if a != 0], Coh(0))


def get_rational_cocycle(
    Coh, sign=1, use_magma=True, bound=3, return_all=False, **kwargs
):
    F = Coh.group().base_ring()
    if F.signature()[1] == 0 or (
        F.signature()[1] == 1 and "G" not in Coh.group()._grouptype
    ):
        K = (Coh.hecke_matrix(oo).transpose() - sign).kernel().change_ring(QQ)
    else:
        K = Matrix(QQ, Coh.dimension(), Coh.dimension(), 0).kernel()

    component_list = []
    good_components = []
    if K.dimension() == 1:
        good_components.append(K)
    else:
        component_list.append(K)

    bad_locus = kwargs.get("bad_locus", None)
    if bad_locus is None:
        disc = Coh.S_arithgroup().Gpn.order_discriminant()
    else:
        disc = bad_locus

    if F == QQ:
        x = QQ["x"].gen()
        F = NumberField(x, names="a")
    q = ZZ(1)
    g0 = None
    num_hecke_operators = 0
    while len(component_list) > 0 and num_hecke_operators < bound:
        verbose("num_hecke_ops = %s" % num_hecke_operators)
        verbose("len(components_list) = %s" % len(component_list))
        q = q.next_prime()
        for qq, e in F.ideal(q).factor():
            if ZZ(qq.norm()).is_prime() and not qq.divides(F.ideal(disc)):
                verbose("qq_gens = %s (norm = %s)" % (qq.gens_reduced()[0], qq.norm()))
                try:
                    Aq = (
                        Coh.hecke_matrix(
                            qq.gens_reduced()[0], g0=g0, use_magma=use_magma
                        )
                        .transpose()
                        .change_ring(QQ)
                    )
                except MagmaForbiddenError:
                    raise
                except (RuntimeError, TypeError) as e:
                    verbose("error_reported by hecke_matrix: %s" % e)
                    continue
                verbose("Computed hecke matrix at qq = %s" % qq)
                old_component_list = component_list
                component_list = []
                num_hecke_operators += 1
                for U in old_component_list:
                    V = Aq.decomposition_of_subspace(U)
                    for U0, is_irred in V:
                        if Aq.restrict(U0).eigenvalues()[0] == ZZ(qq.norm()) + 1:
                            continue  # Do not take Eisenstein classes.
                        if U0.dimension() == 1:
                            good_components.append(U0)
                        elif is_irred:  # Bad
                            continue
                        else:  # U0.dimension() > 1 and not is_irred
                            component_list.append(U0)
                if len(good_components) > 0 and not return_all:
                    K = good_components[0]
                    col = [ZZ(o) for o in (K.denominator() * K.matrix()).list()]
                    return sum(
                        [a * Coh.gen(i) for i, a in enumerate(col) if a != 0], Coh(0)
                    )
                if len(component_list) == 0 or num_hecke_operators >= bound:
                    break

    if len(good_components) == 0:
        raise ValueError("Group does not seem to be attached to an elliptic curve")
    else:
        if return_all:
            ans = []
            for K in good_components:
                col = [ZZ(o) for o in (K.denominator() * K.matrix()).list()]
                ans.append(
                    sum([a * Coh.gen(i) for i, a in enumerate(col) if a != 0], Coh(0))
                )
            return ans
        else:
            K = good_components[0]
            col = [ZZ(o) for o in (K.denominator() * K.matrix()).list()]
            return sum([a * Coh.gen(i) for i, a in enumerate(col) if a != 0], Coh(0))


def get_twodim_cocycle(
    Coh, sign=1, use_magma=True, bound=5, hecke_data=None, return_all=False, **kwargs
):
    outfile = kwargs.get("outfile", None)
    F = Coh.group().base_ring()
    if F == QQ:
        F = NumberField(PolynomialRing(QQ, "x").gen(), names="r")
    component_list = []
    good_components = []
    if F.signature()[1] == 0 or (
        F.signature() == (0, 1) and "G" not in Coh.group()._grouptype
    ):
        Tinf = Coh.hecke_matrix(oo).transpose()
        K = (Tinf - sign).kernel().change_ring(QQ)
        if K.dimension() >= 2:
            component_list.append((K, [(oo, Tinf)]))
        fwrite("Too charpoly = %s" % Tinf.charpoly().factor(), outfile)
    else:
        K = Matrix(QQ, Coh.dimension(), Coh.dimension(), 0).kernel()
        if K.dimension() >= 2:
            component_list.append((K, []))

    bad_locus = kwargs.get("bad_locus", None)
    if bad_locus is None:
        disc = Coh.S_arithgroup().Gpn.order_discriminant()
    else:
        disc = bad_locus

    q = ZZ(1)
    g0 = None
    num_hecke_operators = 0
    if hecke_data is not None:
        qq = F.ideal(hecke_data[0])
        pol = hecke_data[1]
        Aq = (
            Coh.hecke_matrix(qq.gens_reduced()[0], use_magma=use_magma)
            .transpose()
            .change_ring(QQ)
        )
        fwrite(
            "ell = (%s,%s), T_ell charpoly = %s"
            % (qq.norm(), qq.gens_reduced()[0], Aq.charpoly().factor()),
            outfile,
        )
        U0 = component_list[0][0].intersection(pol.subs(Aq).left_kernel())
        if U0.dimension() != 2:
            raise ValueError("Hecke data does not suffice to cut out space")
        good_component = (
            U0.denominator() * U0,
            component_list[0][1] + [(qq.gens_reduced()[0], Aq)],
        )
        row0 = good_component[0].matrix().rows()[0]
        col0 = [QQ(o) for o in row0.list()]
        clcm = lcm([o.denominator() for o in col0])
        col0 = [ZZ(clcm * o) for o in col0]
        flist = []
        for row0 in good_component[0].matrix().rows():
            col0 = [QQ(o) for o in row0.list()]
            clcm = lcm([o.denominator() for o in col0])
            col0 = [ZZ(clcm * o) for o in col0]
            flist.append(sum([a * phi for a, phi in zip(col0, Coh.gens())], Coh(0)))
        return flist, [
            (ell, o.restrict(good_component[0])) for ell, o in good_component[1]
        ]
    while len(component_list) > 0 and num_hecke_operators < bound:
        verbose("num_hecke_ops = %s" % num_hecke_operators)
        verbose("len(components_list) = %s" % len(component_list))
        q = q.next_prime()
        verbose("q = %s" % q)
        fact = F.ideal(q).factor()
        dfact = F.ideal(disc).factor()
        for qq, e in fact:
            verbose("Trying qq = %s" % qq)
            if qq in [o for o, _ in dfact]:
                verbose("Skipping because qq divides D...")
                continue
            if ZZ(qq.norm()).is_prime() and not qq.divides(F.ideal(disc)):
                try:
                    Aq = (
                        Coh.hecke_matrix(
                            qq.gens_reduced()[0], g0=g0, use_magma=use_magma
                        )
                        .transpose()
                        .change_ring(QQ)
                    )
                except MagmaForbiddenError:
                    raise
                except (RuntimeError, TypeError) as e:
                    verbose(
                        "Skipping qq (=%s) because Hecke matrix could not be computed..."
                        % qq.gens_reduced()[0]
                    )
                    continue
                except KeyboardInterrupt:
                    verbose(
                        "Skipping qq (=%s) by user request..." % qq.gens_reduced()[0]
                    )
                    num_hecke_operators += 1
                    sleep(1)
                    continue
                verbose("Computed hecke matrix at qq = %s" % qq)
                fwrite(
                    "ell = (%s,%s), T_ell charpoly = %s"
                    % (qq.norm(), qq.gens_reduced()[0], Aq.charpoly().factor()),
                    outfile,
                )
                old_component_list = component_list
                component_list = []
                num_hecke_operators += 1
                for U, hecke_data in old_component_list:
                    V = Aq.decomposition_of_subspace(U)
                    for U0, is_irred in V:
                        if U0.dimension() == 1:
                            continue
                        if U0.dimension() == 2 and is_irred:
                            good_components.append(
                                (
                                    U0.denominator() * U0,
                                    deepcopy(hecke_data) + [(qq.gens_reduced()[0], Aq)],
                                )
                            )
                        else:  # U0.dimension() > 2 or not is_irred
                            component_list.append(
                                (
                                    U0.denominator() * U0,
                                    deepcopy(hecke_data) + [(qq.gens_reduced()[0], Aq)],
                                )
                            )
                if len(good_components) > 0 and not return_all:
                    flist = []
                    for row0 in good_components[0][0].matrix().rows():
                        col0 = [QQ(o) for o in row0.list()]
                        clcm = lcm([o.denominator() for o in col0])
                        col0 = [ZZ(clcm * o) for o in col0]
                        flist.append(
                            sum([a * phi for a, phi in zip(col0, Coh.gens())], Coh(0))
                        )
                    return flist, [
                        (ell, o.restrict(good_components[0][0]))
                        for ell, o in good_components[0][1]
                    ]
                if len(component_list) == 0 or num_hecke_operators >= bound:
                    break

    if len(good_components) == 0:
        if not return_all:
            raise ValueError("Group does not seem to be attached to an abelian surface")
        else:
            return []
    if return_all:
        ans = []
        for K, hecke_data in good_components:
            flist = []
            for row0 in K.matrix().rows():
                col0 = [QQ(o) for o in row0.list()]
                clcm = lcm([o.denominator() for o in col0])
                col0 = [ZZ(clcm * o) for o in col0]
                flist.append(sum([a * phi for a, phi in zip(col0, Coh.gens())], Coh(0)))
            ans.append((flist, [(ell, o.restrict(K)) for ell, o in hecke_data]))
        return ans
    else:
        flist = []
        for row0 in good_components[0][0].matrix().rows():
            col0 = [QQ(o) for o in row0.list()]
            clcm = lcm([o.denominator() for o in col0])
            col0 = [ZZ(clcm * o) for o in col0]
            flist.append(sum([a * phi for a, phi in zip(col0, Coh.gens())], Coh(0)))
        return flist, [
            (ell, o.restrict(good_components[0][0])) for ell, o in good_components[0][1]
        ]
