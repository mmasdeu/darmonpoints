######################
##                  ##
##    QUATERNIONIC  ##
##    ARITHMETIC    ##
##    GROUP         ##
##                  ##
######################
from collections import defaultdict
from itertools import chain, groupby, islice, product, starmap, tee
from os.path import dirname

from sage.algebras.quatalg.all import QuaternionAlgebra
from sage.functions.trig import arctan
from sage.groups.group import AlgebraicGroup
from sage.matrix.constructor import Matrix
from sage.matrix.constructor import Matrix as matrix
from sage.misc.cachefunc import cached_method
from sage.misc.lazy_attribute import lazy_attribute
from sage.misc.misc_c import prod
from sage.misc.persist import db
from sage.misc.timing import walltime
from sage.misc.verbose import verbose
from sage.modular.arithgroup.congroup_gamma0 import Gamma0_constructor as Gamma0
from sage.modular.btquotients.btquotient import BruhatTitsTree
from sage.modular.cusps import Cusp
from sage.modules.free_module import FreeModule_generic
from sage.modules.free_module_element import free_module_element as vector
from sage.rings.complex_mpfr import ComplexField
from sage.rings.finite_rings.integer_mod_ring import IntegerModRing as Zmod
from sage.rings.integer_ring import Z as ZZ
from sage.rings.number_field.number_field import NumberField, QuadraticField
from sage.rings.padics.factory import Qp, Qq
from sage.rings.polynomial.polynomial_ring_constructor import PolynomialRing
from sage.rings.rational_field import Q as QQ
from sage.rings.real_mpfr import RR, RealField
from sage.structure.element import MultiplicativeGroupElement
from sage.structure.parent import Parent
from sage.structure.sage_object import SageObject, load, save

from .arithgroup import (
    ArithGroup_nf_fuchsian,
    ArithGroup_nf_kleinian,
    ArithGroup_nf_matrix,
    ArithGroup_nf_matrix_new,
    ArithGroup_rationalmatrix,
    ArithGroup_rationalquaternion,
)
from .homology_abstract import ArithHomology, HomologyGroup
from .representations import TrivialAction
from .util import *


class BTEdge(SageObject):
    r"""
    A BTEdge is represented by an element `gamma`, and then a flag called `reverse`.
    The flag reverse indicates whether we refer to the opposite edge of the one
    represented by `gamma`.
    """

    def __init__(self, reverse, gamma):
        self.reverse = reverse
        self.gamma = gamma
        set_immutable(self.gamma)

    def _repr_(self):
        return "(%s)^%s" % (self.gamma, "+" if self.reverse is False else "-")

    def __iter__(self):
        return iter([self.reverse, self.gamma])


def attach_kleinian_code(magma):
    page_path = dirname(__file__) + "/KleinianGroups-1.0/klngpspec"
    magma.attach_spec(page_path)
    magma.eval("Page_initialized := true")
    return


def is_page_initialized(magma):
    try:
        return magma.eval("Page_initialized") == "true"
    except RuntimeError:
        return False


def BigArithGroup(
    p,
    quat_data,
    level,
    base=None,
    grouptype=None,
    seed=None,
    use_sage_db=False,
    magma=None,
    logfile=None,
    **kwargs,
):
    backend = kwargs.get("backend", None)
    needs_magma = backend == "magma"
    if magma is None and needs_magma:
        try:
            from sage.interfaces.magma import Magma

            magma = Magma(logfile=logfile)
        except RuntimeError:
            print("Could not initialize Magma. Continue at your own risk!")
            pass
    if magma is not None:
        try:
            if seed is not None:
                magma.eval("SetSeed(%s)" % seed)
            if not is_page_initialized(magma):
                attach_kleinian_code(magma)
            if logfile is not None:
                magma.eval('SetVerbose("Kleinian",2)')
        except RuntimeError:
            pass
    a, b = None, None
    try:
        discriminant = ZZ(quat_data)
        if base is not None:
            assert base == QQ
        else:
            base = QQ
        fname = "arithgroup%s_%s_%s_%s.sobj" % (
            seed,
            p,
            discriminant,
            level,
        )  # Fix this name
    except TypeError:
        a, b = quat_data
        if base is None:
            base = a.parent()
        discriminant = QuaternionAlgebra(base, a, b).discriminant()
        fname = "arithgroup%s_%s_%s_%s.sobj" % (
            seed,
            p,
            discriminant,
            level,
        )  # Fix this name
    if base != QQ:
        use_sage_db = False  # This is not implemented yet

    if grouptype is None:
        if base == QQ:
            grouptype = "PSL2"
        else:
            grouptype = "PSL2"  # DEBUG, was PGL2

    if use_sage_db:
        try:
            newobj = db(fname)
        except OSError:
            verbose("Group not found in database. Computing from scratch.")
            newobj = BigArithGroup_class(
                base,
                p,
                discriminant,
                level,
                seed,
                grouptype=grouptype,
                magma=magma,
                **kwargs,
            )
            newobj.save_to_db()
    else:
        if a is not None:
            newobj = BigArithGroup_class(
                base,
                p,
                discriminant,
                abtuple=(a, b),
                level=level,
                seed=seed,
                grouptype=grouptype,
                magma=magma,
                **kwargs,
            )
        else:
            newobj = BigArithGroup_class(
                base,
                p,
                discriminant,
                level=level,
                seed=seed,
                grouptype=grouptype,
                magma=magma,
                **kwargs,
            )
    return newobj


class BigArithGroup_class(AlgebraicGroup):
    r"""
    This class holds information about the group `\Gamma`: a finite
    presentation for it, a solution to the word problem,...

    Initializes the group attached to a `\ZZ[1/p]`-order of the rational quaternion algebra of
    discriminant `discriminant` and  level `n`.

    TESTS:

        sage: from darmonpoints.sarithgroup import BigArithGroup
        sage: GS = BigArithGroup(7,6,1,outfile='/tmp/darmonpoints.tmp',use_shapiro=False)
        sage: G = GS.small_group()
        sage: a = G([2,2,1,1,1,-3])
        sage: b = G([2,2,2])
        sage: c = G([3])
        sage: print(a * b) # random
        -236836769/2 + 120098645/2*i - 80061609/2*j - 80063439/2*k
        sage: b.quaternion_rep # random
        846 - 429*i + 286*j + 286*k
    """

    def __init__(
        self,
        base,
        p,
        discriminant,
        abtuple=None,
        level=1,
        outfile=None,
        magma=None,
        character=None,
        **kwargs,
    ):
        seed = kwargs.get("seed", None)
        self.seed = seed
        self.magma = magma
        self._use_shapiro = kwargs.get("use_shapiro", False)
        self._hardcode_matrices = False  # kwargs.get('hardcode_matrices', (abtuple is None and discriminant == 1) or abtuple == (1,1))
        nscartan = kwargs.get("nscartan", None)
        if seed is not None and magma is not None:
            verbose("Setting Magma seed to %s" % seed)
            self.magma.eval("SetSeed(%s)" % seed)
        self.F = base
        if self.F != QQ:
            Fideal = self.F.ideal
            self.ideal_p = Fideal(p)
            self.norm_p = ZZ(p.norm())
            self.discriminant = Fideal(discriminant)
            self.level = Fideal(level)
        else:
            Fideal = ZZ
            self.ideal_p = ZZ(p)
            self.norm_p = ZZ(p)
            self.discriminant = ZZ(discriminant)
            self.level = ZZ(level)

        if nscartan is not None:
            self.level *= nscartan

        if self._hardcode_matrices:
            assert abtuple is None and self.discriminant == 1 or abtuple == (1, 1)

        self.p = self.norm_p.prime_divisors()[0]
        if not self.ideal_p.is_prime():
            raise ValueError("p (=%s) must be prime" % self.p)

        if self._use_shapiro:
            covol = covolume(self.F, self.discriminant, self.level)
        else:
            covol = covolume(self.F, self.discriminant, self.ideal_p * self.level)
        verbose("Estimated Covolume = %s" % covol)
        difficulty = covol**2
        verbose("Estimated Difficulty = %s" % difficulty)

        info_magma = kwargs.pop("info_magma", None)

        verbose("Initializing arithmetic group G(n)...")
        t = walltime()
        q = kwargs.get("extra_q", 1)
        self.ideal_q = Fideal(q)
        lev = self.ideal_q * self.level
        if character is not None:
            lev = [lev, character]
        kwargs["O_magma"] = kwargs.pop("GnBasis", None)
        self.Gn = kwargs.get("Gn", None)
        if self.Gn is None:
            self.Gn = ArithGroup(
                self.F,
                self.discriminant,
                abtuple,
                lev,
                info_magma=info_magma,
                magma=magma,
                compute_presentation=True,
                **kwargs,
            )
        self.Gn.embed = self.embed
        self.Gn.get_embedding = self.get_embedding
        self.Gn.embedding_precision = self.embedding_precision

        verbose("Initializing arithmetic group G(pn)...")
        kwargs["O_magma"] = kwargs.pop("GpnBasis", None)
        lev = self.ideal_p * self.level
        if character is not None:
            lev = [lev, character]
        self.Gpn = kwargs.get("Gpn", None)
        if self.Gpn is None:
            if info_magma is None:
                info_magma = self.Gn
            self.Gpn = ArithGroup(
                self.F,
                self.discriminant,
                abtuple,
                lev,
                info_magma=info_magma,
                magma=magma,
                compute_presentation=not self._use_shapiro,
                **kwargs,
            )
        t = walltime(t)
        verbose("Time for calculation T = %s" % t)
        verbose("T = %s x difficulty" % RealField(25)(t / difficulty))
        self.Gpn.get_embedding = self.get_embedding
        self.Gpn.embed = self.embed
        self.Gpn.embedding_precision = self.embedding_precision

        if hasattr(self.Gpn.B, "is_division_algebra"):
            fwrite(
                "# B = F<i,j,k>, with i^2 = %s and j^2 = %s"
                % (self.Gpn.B.gens()[0] ** 2, self.Gpn.B.gens()[1] ** 2),
                outfile,
            )
            fwrite("# disc(B) = %s" % self.Gpn.B.discriminant(), outfile)
        else:
            fwrite("# B = M_2(F)", outfile)
        # Stored data (see arithgroup_io): the p-adic splitting has to be set before the first call
        # to get_embedding, and the BT representatives before the first call to get_BT_reps
        padic_splitting = kwargs.pop("padic_splitting", None)
        if padic_splitting is not None:
            self.Gpn._stored_padic_splitting = padic_splitting
        BT_reps = kwargs.pop("BT_reps", None)
        if BT_reps is not None:
            self._stored_BT_reps = [set_immutable(self.Gn.B(o)) for o in BT_reps]
        self._prec = -1
        iotap = self.get_embedding(200)
        fwrite(
            "# Local embedding B to M_2(Q_p) sends i to %s and j to %s"
            % (
                iotap(self.Gn.B.gen(0)).apply_map(lambda o: o.add_bigoh(5)).list(),
                iotap(self.Gn.B.gen(1)).apply_map(lambda o: o.add_bigoh(5)).list(),
            ),
            outfile,
        )
        try:
            basis_data_1 = list(self.Gn.Obasis)
            if not self.use_shapiro():
                basis_data_p = list(self.Gpn.Obasis)
        except AttributeError:
            try:
                basis_data_1 = self.Gn._get_basis_invmat().inverse().columns()
                if not self.use_shapiro():
                    basis_data_p = self.Gpn._get_basis_invmat().inverse().columns()
            except AttributeError:
                basis_data_1 = "?"
                basis_data_p = "?"
        fwrite("# R with basis %s" % basis_data_1, outfile)
        self.Gn.get_Up_reps = self.get_Up_reps
        if not self.use_shapiro():
            fwrite("# R(p) with basis %s" % basis_data_p, outfile)
            self.Gpn.get_Up_reps = self.get_Up_reps
        wp = kwargs.pop("wp", None)
        if wp is not None:
            self.set_wp(wp)  # Checks that it is valid
        else:
            self.wp()
        self.BT = BruhatTitsTree(self.norm_p)
        verbose("Done initializing arithmetic groups")
        verbose("Done initialization of BigArithmeticGroup")

    def base_field(self):
        return self.F

    def quaternion_algebra(self):
        return self.Gn.B

    def clear_cache(self):
        self.Gn.clear_cache()
        if not self.use_shapiro():
            self.Gpn.clear_cache()

    def _repr_(self):
        return (
            "S-Arithmetic Rational Group attached to data p = %s,  disc = %s, level = %s"
            % (self.p, self.discriminant, self.level)
        )

    def prime(self):
        return self.p

    def use_shapiro(self):
        return self._use_shapiro

    def base_ring_local_embedding(self, prec=None):
        if self.F == QQ:
            if prec is not None:
                return self.F.hom([Qp(self.p, prec)(1)], check=False)
            else:
                return self.F.Hom(self.F).identity()
        else:
            self.local_splitting(prec)
            if hasattr(self.Gpn, "_F_to_local"):
                self.Gn._F_to_local = self._F_to_local
                return self._F_to_local
            else:
                self.Gpn._F_to_local = self._F_to_local
                return self._F_to_local

    @cached_method
    def get_gis_local(self, prec):
        return [self.embed(o, prec) for o in self.get_gis()]

    @cached_method
    def get_gitildes_local(self, prec):
        return [self.embed(o, prec) for o in self.get_gitildes()]

    @cached_method
    def get_gis(self):
        return [g**-1 for g in self.get_BT_reps()]

    @cached_method
    def get_gitildes(self):
        return [self.Gn.B(1)] + [g**-1 for g in self.get_BT_reps_twisted()[1:]]

    def clear_local_splitting(self):
        del self.Gpn._11
        del self.Gpn._II
        del self.Gpn._JJ
        del self.Gpn._KK

    def local_splitting(self, prec):
        r"""
        Finds an embedding of the definite quaternion algebra
        into the algebra of 2x2 matrices with coefficients in `\QQ_p`.

        INPUT:

        - prec -- Integer. The precision of the splitting.

        OUTPUT:

        - Matrices I, J, K giving the splitting.

        EXAMPLES::

            sage: from darmonpoints.sarithgroup import BigArithGroup
            sage: X = BigArithGroup(13,2*3,1,outfile='/tmp/darmonpoints.tmp')
            sage: One, II, JJ, KK = X.local_splitting(10)
            sage: B = X.Gn.B
            sage: II**2 == QQ(B.gen(0)**2)
            True

        """
        if prec is None or prec <= self._prec:
            try:
                return self._11, self.Gpn._II, self.Gpn._JJ, self.Gpn._KK
            except AttributeError:
                pass
        old = None
        if prec is not None and self._prec > 0:
            old = getattr(self.Gpn, "_II", None), getattr(self.Gpn, "_JJ", None)
        stored = "_stored_padic_splitting" in self.Gpn.__dict__
        if self.F == QQ and old is not None and None not in old and not stored:
            # A splitting is already in use (cached matrices, lifted cocycles):
            # Hensel-lift it to the new precision. Computing a new one (Magma's
            # pMatrixRing) may give a different conjugate, and mixing the two
            # gives wrong values.
            R = Qp(self.p, prec)
            a, b = self.Gpn.B.invariants()
            I, J = lift_padic_splitting(R(a), R(b), old[0], old[1], self.p, prec)
            K = I * J
            self.Gpn._II, self.Gpn._JJ, self.Gpn._KK = I, J, K
            self.Gpn._prec = prec
            self._F_to_local = QQ.hom([R.one()])
            self._11 = I.parent()(1)
            return self._11, I, J, K
        (I, J, K), F_to_local = self.Gpn._compute_padic_splitting(self.ideal_p, prec)
        self._F_to_local = F_to_local
        self._11 = I.parent()(1)
        return self._11, I, J, K

    def save_to_db(self):
        fname = "arithgroup%s_%s_%s_%s.sobj" % (
            self.seed,
            self.p,
            self.discriminant,
            self.level,
        )
        self.db(fname)

    def small_group(self):
        return self.Gpn

    def large_group(self):
        return self.Gn

    def is_in_Gpn_order(self, x):
        return self.Gpn._is_in_order(x)

    def Gpn_Obasis(self):
        return self.Gpn._get_O_basis()

    def Gpn_denominator(self, x):
        return self.Gpn._denominator(x)

    def edge_from_quaternion(self, gamma):
        p = self.norm_p
        g = self.embed(gamma.conjugate(), 20)
        vv = min([o.valuation() for o in g.list()])
        g = p**-vv * g
        e = self.BT.opposite(self.BT.edge(g))
        e.set_immutable()
        return e

    def edges_leaving_even_vertex(self, gamma):
        return [g * gamma for g in self.get_BT_reps()]

    def edges_entering_odd_vertex(self, gamma):
        return [g * gamma for g in self.get_BT_reps_twisted()]

    @cached_method
    def get_BT_reps(self):
        stored = self.__dict__.get("_stored_BT_reps")
        if stored is not None:
            return list(stored)
        reps = [self.Gpn.B(1)] + [None for i in range(self.p)]
        emb = self.get_embedding(20)
        matrices = [(i + 1, matrix(QQ, 2, 2, [i, 1, -1, 0])) for i in range(self.p)]
        if self._hardcode_matrices:  # DEBUG
            verbose("Using hard-coded matrices for BT")
            wp = self.wp()
            if self.F == QQ and self.discriminant == 1:
                lam = -wp.determinant()
            else:
                lam = -wp.reduced_norm()

            if self.F == QQ:
                alist = range(self.prime())
                pi = self.prime()
            else:
                alist = self.ideal_p.residues()
                pi = self.ideal_p.gens_reduced()[0]
            return [self.Gpn(1).quaternion_rep] + [
                1
                / pi
                * wp
                * self.Gn.matrix_to_quaternion(matrix(self.F, 2, 2, [1, -a, 0, pi]))
                for a in alist
            ]
        else:
            wp = self.wp()
            try:
                lam = -wp.determinant()
            except AttributeError:
                lam = -wp.reduced_norm()
            n_iters = 0
            random = False if self.p <= 17 else True  # DEBUG - hardcoded bound here...
            for elt0 in self.Gn.enumerate_elements(random=random):
                replist = [r for r in reps if r is not None]
                elt = (
                    replist[ZZ.random_element(0, len(replist))]
                    * elt0
                    * replist[ZZ.random_element(0, len(replist))]
                )
                n_iters += 1
                new_inv = elt**-1
                embelt = emb(elt)
                sk = lam * new_inv * wp**-1
                # embsk = emb(sk)
                # if (embsk[0,0] - 1).valuation() > 0 and embsk[1,0].valuation() > 0\
                #    and all([not self.is_in_Gpn_order(o * new_inv) for o in reps if o is not None]):
                if (embelt[0, 0] - 1).valuation() > 0 and all(
                    [
                        not self.is_in_Gpn_order(o * new_inv)
                        for o in reps
                        if o is not None
                    ]
                ):
                    if hasattr(self.Gpn, "nebentypus"):
                        tmp = self.do_tilde(embelt) ** -1
                        tmp = tmp[0, 0] / (self.p ** tmp[0, 0].valuation())
                        tmp = ZZ(tmp.lift()) % self.Gpn.level
                        if tmp not in self.Gpn.nebentypus:
                            continue
                    if hasattr(self, "local_condition") and (
                        (self.local_condition(sk)[0, 0] - 1).valuation() == 0
                        or (self.local_condition(sk)[1, 0]).valuation() == 0
                    ):
                        continue
                    for idx, o1 in enumerate(matrices):
                        i, mat = o1
                        if is_in_Gamma0loc(embelt * mat, det_condition=False):
                            reps[i] = set_immutable(elt)
                            del matrices[idx]
                            verbose(
                                "%s, len = %s/%s"
                                % (n_iters, self.p + 1 - len(matrices), self.p + 1)
                            )
                            if len(matrices) == 0:
                                return reps
                            break

    def do_tilde(self, g, wp=None):
        if wp is None:
            wp = self.wp()
        if self.F == QQ and self.discriminant == 1:
            lam = -wp.determinant()
        else:
            lam = -wp.reduced_norm()
        ans = 1 / lam * wp * g * wp
        set_immutable(ans)
        return ans

    @cached_method
    def get_BT_reps_twisted(self):
        ans = [self.Gn.B(1)] + [self.do_tilde(g) for g in self.get_BT_reps()[1:]]
        _ = [set_immutable(o) for o in ans]
        return ans

    @cached_method
    def get_Up_reps(self):
        if self._hardcode_matrices:
            try:
                pi = self.ideal_p.gens_reduced()[0]
                alist = list(self.ideal_p.residues())
            except AttributeError:
                pi = self.prime()
                alist = [a for a in range(pi)]

            Upreps0 = [
                Matrix(self.F, 2, 2, [pi, a, 0, 1]) for a in alist
            ]  # This was written for p-adic L-functions
            Upreps = [self.small_group().matrix_to_quaternion(o) for o in Upreps0]
            _ = [set_immutable(o) for o in Upreps]
            return Upreps
        else:
            wp = self.wp()
            lam = (
                -wp.determinant()
                if self.F == QQ and self.discriminant == 1
                else -wp.reduced_norm()
            )
            Upreps = [lam * o**-1 * wp**-1 for o in self.get_BT_reps()[1:]]
            _ = [set_immutable(o) for o in Upreps]
            return Upreps

    @cached_method
    def get_Up_reps_bianchi(self, pi, pi_bar):
        if not self._hardcode_matrices:
            raise NotImplementedError("For Bianchi, need to hardcode matrices")
        B = self.small_group().B
        # alist = range(self.prime())
        alist = list(self.ideal_p.residues())
        Upreps0 = [Matrix(self.F, 2, 2, [pi, a, 0, 1]) for a in alist]
        Upreps_bar0 = [Matrix(self.F, 2, 2, [pi_bar, a, 0, 1]) for a in alist]
        Upreps = [self.small_group().matrix_to_quaternion(o) for o in Upreps0]
        Upreps_bar = [self.small_group().matrix_to_quaternion(o) for o in Upreps_bar0]
        for o in Upreps:
            set_immutable(o)
        for o in Upreps_bar:
            set_immutable(o)
        return Upreps, Upreps_bar

    def get_covering(self, depth):
        return self.subdivide(
            [BTEdge(False, o) for o in self.get_BT_reps_twisted()], 1, depth - 1
        )

    def get_Zp_covering(self, depth):
        return self.subdivide(
            [BTEdge(False, o) for o in self.get_BT_reps_twisted()[1:]], 1, depth - 1
        )

    def get_edges_upto(self, depth):
        return [gamma for d in range(depth + 1) for rev, gamma in self.get_covering(d)]

    @cached_method
    def construct_edge_reps(self, depth):
        return {
            self.edge_from_quaternion(gamma): gamma
            for gamma in self.get_edges_upto(depth)
        }

    def subdivide(self, edgelist, parity, depth):
        if depth < 0:
            return []
        if depth == 0:
            for rev, gamma in edgelist:
                set_immutable(gamma)
                return edgelist
        newEgood = []
        for rev, gamma in edgelist:
            if parity % 2 == 0:
                newEgood.extend(
                    [BTEdge(not rev, e * gamma) for e in self.get_BT_reps_twisted()[1:]]
                )
            else:
                newEgood.extend(
                    [BTEdge(not rev, e * gamma) for e in self.get_BT_reps()[1:]]
                )
        return self.subdivide(newEgood, 1 - parity, depth - 1)

    def set_wp(self, wp):
        wp = self.quaternion_algebra()(wp)
        if self._hardcode_matrices:  # DEBUG, this is untested!
            self._wp = wp
            return self._wp
        epsinv = matrix(QQ, 2, 2, [0, -1, self.prime(), 0]) ** -1

        set_immutable(wp)
        ans = 0
        if not is_in_Gamma0loc(self.embed(wp, 20) * epsinv, det_condition=False):
            ans += 1
        if not all(
            self.Gpn._is_in_order(wp**-1 * g * wp) for g in self.Gpn._get_O_basis()
        ):
            ans += 2
        if not self.Gpn._is_in_order(wp):
            ans += 4
        if ans > 0:
            verbose("Rejected wp (code %s)" % ans)
            raise TypeError("Wrong wp (code %s)" % ans)
        self._wp = wp
        return self._wp

    @cached_method
    def embed_wp(self, prec):
        return self.embed(self.wp(), prec)

    def _matrix_algebra_wp(self):
        r"""
        An Atkin-Lehner element at `P` for the order of ``Gpn`` when `B = M_2(F)`,
        in the matrix model of its basis (see ``_get_O_basis``), in which the
        order consists of the matrices whose lower left entry lies in the level
        `N = P N'`.

        It is `W = [[\pi x, y], [n, \pi]]`, where `\pi` generates `P`, `n`
        generates `N`, `\pi x \equiv 1 \pmod{N'}` and `y = \pi (\pi x - 1) / n`,
        so that `\det W = \pi`.

        TESTS:

        The `p`-adic embedding sends the group into `\Gamma_0(p)`, and `w_P`
        normalizes the order::

            sage: from darmonpoints.sarithgroup import BigArithGroup
            sage: F.<i> = QuadraticField(-1)
            sage: P = F.ideal(2 + i)
            sage: G = BigArithGroup(P, (F(1), F(1)), F.ideal(3), base=F, use_shapiro=False, outfile='/tmp/darmonpoints.tmp')
            sage: Gp = G.small_group()
            sage: mats = [G.embed(g.quaternion_rep, 20) for g in Gp.gens()]
            sage: all(m.determinant() == 1 and m[1, 0].valuation() >= 1 for m in mats)
            True
            sage: wp = G.wp()
            sage: F.ideal(wp.reduced_norm()) == P
            True
            sage: all(Gp._is_in_order(wp**-1 * b * wp) for b in Gp._get_O_basis())
            True
        """
        F = self.F
        Gpn = self.Gpn
        pi = self.ideal_p.gens_reduced()[0]
        N = F.ideal(Gpn.level)
        n = N.gens_reduced()[0]
        Nprime = N / self.ideal_p
        if Nprime == F.ideal(1):
            x = F(0)
        else:
            x = F.ideal(pi).element_1_mod(Nprime) / pi
        y = pi * (pi * x - 1) / n
        a, b, c, d = pi * x, y, n, pi
        assert a * d - b * c == pi
        i, j, k = Gpn.B.gens()
        return a * (1 + i) / 2 + b * (j + k) / 2 + c * (j - k) / 2 + d * (1 - i) / 2

    def wp(self, **kwargs):
        if self._hardcode_matrices:
            return self.Gn.matrix_to_quaternion(
                matrix(self.F, 2, 2, [0, -1, self.prime(), 0])
            )
        try:
            return self._wp
        except AttributeError:
            pass
        verbose("Finding a suitable wp...")
        if (
            getattr(self.Gpn, "_backend", "magma") == "pari"
            and getattr(self.Gpn, "_QA", None) is None
            and self.F != QQ
            and self.Gpn.B.invariants() == (1, 1)
        ):
            try:
                return self.set_wp(self._matrix_algebra_wp())
            except (TypeError, ValueError, ArithmeticError):
                verbose("Atkin-Lehner candidate rejected, falling back to search")
        if (
            getattr(self.Gpn, "_backend", "magma") == "pari"
            and getattr(self.Gpn, "_QA", None) is not None
        ):
            pgen = self.ideal_p if self.F == QQ else self.ideal_p.gens_reduced()[0]
            wp = self.Gpn._QA.normalizer_element_of_norm(self.Gpn._O_mat, pgen)
            if wp is not None:
                try:
                    return self.set_wp(wp)
                except TypeError:
                    verbose("Atkin-Lehner candidate rejected, falling back to search")
            # Search the short elements of the order of Gpn whose reduced norm
            # generates p (Atkin-Lehner elements are short)

            def test(x):
                try:
                    self.set_wp(x)
                    return True
                except TypeError:
                    return False

            wp = self.Gpn._QA.search_elements_of_norm(self.Gpn._O_mat, pgen, test)
            if wp is not None:
                return self._wp
            verbose("No wp found among short elements, falling back to random search")
        i = 0
        max_iterations = kwargs.get("max_iterations", -1)
        try:
            iter_candidates = self._iter_candidates
        except AttributeError:
            self._iter_candidates = self.Gn.generate_wp_candidates(
                self.p, self.ideal_p, **kwargs
            )
            iter_candidates = self._iter_candidates
        for wp in iter_candidates:
            if i % 50000 == 0:
                verbose("Done %s iterations" % i)
            if i == max_iterations:
                raise RuntimeError("Trouble finding wp by enumeration")
            i += 1
            try:
                wp = self.set_wp(wp)
            except TypeError:
                continue
            verbose("wp = %s" % list(wp))
            return wp
        raise RuntimeError("Trouble finding wp by enumeration")

    def embedding_precision(self):
        r"""
        The current precision of the `p`-adic embedding, that is, the precision
        that ``embed(q, -1)`` and ``get_embedding(-1)`` use. It only grows:
        ``get_embedding(prec)`` raises it to ``prec`` when ``prec`` is larger.

        The arithmetic groups ``Gn`` and ``Gpn`` share it (it is hooked to them,
        as ``embed`` and ``get_embedding``), so that their elements can resolve
        the default precision of ``matrix()`` when it is called (see
        ``ArithGroupElement.matrix``).
        """
        return self._prec

    def get_embedding(self, prec):
        r"""
        Returns an embedding of the quaternion algebra
        into the algebra of 2x2 matrices with coefficients in `\QQ_p`.

        INPUT:

        - prec -- Integer. The precision of the splitting.

        """
        if prec == -1:
            prec = self._prec
        if self.F == QQ and self.discriminant == 1:
            R = Qp(self.p, prec)

            def iota(q):
                return q.change_ring(R)

        else:
            mats = self.local_splitting(prec)
            v = self.base_ring_local_embedding(prec)

            def iota(q):
                try:
                    q = q.coefficient_tuple()
                except AttributeError:
                    q = q.list()
                return sum(v(a) * b for a, b in zip(q, mats))

        self._prec = max(prec, self._prec)
        return iota

    def embed(self, q, prec):
        try:
            q = q.quaternion_rep
        except AttributeError:
            pass
        if prec is None:
            return None
        elif prec == -1:
            prec = self._prec
        if self.F == QQ and self.discriminant == 1:
            return set_immutable(q.change_ring(Qp(self.p, prec)))
        else:
            v = self.base_ring_local_embedding(prec)
            if hasattr(q, "rows"):
                return set_immutable(q.apply_map(v))
            try:
                return set_immutable(self.Gn.quaternion_to_matrix(q).apply_map(v))
            except AttributeError:
                pass
            try:
                q = q.coefficient_tuple()
            except AttributeError:
                q = q.list()
            mats = self.local_splitting(prec)
            # return sum(v(o) * m for o, m in zip(q, self.local_splitting(prec))).change_ring(Qp(self.p, prec))
            return set_immutable(
                v(q[0]) + v(q[1]) * mats[1] + v(q[2]) * mats[2] + v(q[3]) * mats[3]
            )

    @cached_method
    def get_amalgam_reps(self):
        return [
            [o**-1 for o in self.get_BT_reps()],
            [o**-1 for o in self.get_BT_reps_twisted()],
        ]

    def reduce_in_amalgam(self, x, return_word=False, check=False):
        if return_word:
            a, wd = self._reduce_in_amalgam(set_immutable(x))
        else:
            try:
                a = self._reduce_fast(set_immutable(x))
            except RecursionError:
                raise RuntimeError("Error in reduce_in_amalgam: %s" % x)
        if check:
            assert self.is_in_Gpn_order(a)
            tmp = a
            reps = [self.get_BT_reps(), self.get_BT_reps_twisted()]
            for i, j in wd:
                tmp = tmp * reps[j][i]
            assert tmp == x
        if return_word:
            return a, wd
        else:
            return a

    def coset_reps(self):
        return self.get_BT_reps()

    @cached_method
    def get_coset_ti(self, x):
        a, wd = self.reduce_in_amalgam(x, return_word=True)
        assert len(wd) <= 1
        if len(wd) == 0:
            return a, 0
        else:
            assert len(wd) == 1
            assert wd[0][1] == 0
            return a, wd[0][0]

    def _reduce_fast(self, x, xl=None):
        p = self.p
        prec = 10
        if xl is None:
            xl = self.embed(x, prec)
        dval = lambda y, z: -min([o.valuation(p) for o in (y * z).list()])
        test_order = lambda y: is_in_Gamma0loc(y)

        if test_order(xl):
            return x
        else:
            gis = self.get_gis()
            gis_local = self.get_gis_local(prec)
            gitildes = self.get_gitildes()
            gitildes_local = self.get_gitildes_local(prec)
            wp = self.embed_wp(prec)
            xtilde = -(p**-1) * wp * xl * wp
            valx = dval(xtilde, 1)
            if valx == 0:
                valx = 1

            i = next(
                (i for i, gl in enumerate(gitildes_local) if dval(xtilde, gl) < valx),
                False,
            )
            if i:
                x = x * gis[i]
                xl = xl * gis_local[i]

            if test_order(xl):
                return set_immutable(x)

            valx = dval(xl, 1)
            if valx == 0:
                valx = 1
            i, g, gl = next(
                (
                    (i, g, gl)
                    for i, (g, gl) in enumerate(zip(gitildes, gitildes_local))
                    if dval(xl, gl) < valx
                ),
                (False, None),
            )
            if i:
                x = set_immutable(x * g)
                xl = xl * gl
            a = self._reduce_fast(x, xl)
            return set_immutable(a)

    def _reduce_in_amalgam(self, x):
        p = self.p
        # Local approach
        dval = lambda y: -min([o.valuation(p) for o in self.embed(y, 10).list()])
        test_order = lambda y: is_in_Gamma0loc(self.embed(y, 10))

        if test_order(x):
            return x, []
        else:
            gis = self.get_gis()
            gitildes = self.get_gitildes()
            xtilde = self.do_tilde(x)
            valx = dval(xtilde)
            if valx == 0:
                valx = 1

            i = next(
                (i for i, g in enumerate(gitildes) if dval(xtilde * g) < valx), False
            )
            x, new_wd = (x * gis[i], [(i, 0)]) if i else (x, [])

            if test_order(x):
                return set_immutable(x), new_wd

            valx = dval(x)
            if valx == 0:
                valx = 1
            i, g = next(
                ((i, g) for i, g in enumerate(gitildes) if dval(x * g) < valx),
                (False, None),
            )
            x, new_wd = (set_immutable(x * g), [(i, 1)] + new_wd) if i else (x, new_wd)

            if len(new_wd) == 0:
                print("Offending input: %s" % x)
                raise RuntimeError
            a, wd = self._reduce_in_amalgam(x)
            return set_immutable(a), wd + new_wd


def MatrixArithGroup(base=None, level=1, **kwargs):
    implementation = kwargs.get("implementation", None)
    if implementation not in ["coset_enum", "geometric"]:
        raise NotImplementedError
    if base is None:
        base = QQ
    if base == QQ:
        return ArithGroup_rationalmatrix(level, **kwargs)
    else:
        if base.signature() != (0, 1):
            raise NotImplementedError(
                "The base should be either QQ or an imaginary quadratic field."
            )
        if implementation == "coset_enum":
            return ArithGroup_nf_matrix_new(base, level, **kwargs)
        elif implementation == "geometric":
            return ArithGroup_nf_matrix(base, base(1), base(1), level, **kwargs)
        else:
            raise RuntimeError('Implementation should be "geometric" or "coset_enum"')


def ArithGroup(base, discriminant, abtuple=None, level=1, magma=None, **kwargs):
    nscartan = kwargs.get("nscartan", None)
    implementation = kwargs.get("implementation", None)
    if implementation is not None:
        if abtuple is not None:
            if abtuple != (1, 1):
                raise ValueError(
                    "Matrix implementations only available for matrix quaternion algebra"
                )
        else:
            if discriminant != 1:
                raise ValueError(
                    "Matrix implementations only available for matrix quaternion algebra"
                )
    if base == QQ:
        discriminant = ZZ(discriminant)
        if discriminant == 1:
            if nscartan is not None:
                from arithgroup_nscartan import ArithGroup_nscartan

                return ArithGroup_nscartan(nscartan, level, magma=magma, **kwargs)
            else:
                return ArithGroup_rationalmatrix(level, magma=magma, **kwargs)
        else:
            if abtuple is not None:
                return ArithGroup_rationalquaternion(
                    abtuple, level, magma=magma, **kwargs
                )
            else:
                return ArithGroup_rationalquaternion(
                    discriminant, level, magma=magma, **kwargs
                )
    else:  # Number Field
        a, b = abtuple
        if base.signature()[1] == 0:
            return ArithGroup_nf_fuchsian(base, a, b, level, magma=magma, **kwargs)
        else:
            if magma is not None and not is_page_initialized(magma):
                attach_kleinian_code(magma)
            if implementation is None:
                if False:  # (a, b) == (1, 1):
                    return MatrixArithGroup(
                        base, level, magma=magma, implementation="geometric", **kwargs
                    )
                else:
                    return ArithGroup_nf_kleinian(
                        base, a, b, level, magma=magma, **kwargs
                    )
            else:
                return MatrixArithGroup(base, level, magma=magma, **kwargs)
