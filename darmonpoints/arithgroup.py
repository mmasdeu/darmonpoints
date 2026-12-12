######################
##                  ##
##    QUATERNIONIC  ##
##    ARITHMETIC    ##
##    GROUP         ##
##                  ##
######################
from collections import defaultdict
from copy import copy
from inspect import currentframe, getfile
from itertools import chain, groupby, islice, product, starmap, tee
from os.path import abspath, dirname
from time import sleep

from sage.algebras.quatalg.all import QuaternionAlgebra
from sage.arith.functions import lcm
from sage.functions.generalized import sgn
from sage.functions.hyperbolic import acosh
from sage.functions.trig import arctan
from sage.geometry.hyperbolic_space.hyperbolic_geodesic import HyperbolicGeodesicUHP
from sage.geometry.hyperbolic_space.hyperbolic_interface import HyperbolicPlane
from sage.groups.free_group import FreeGroup
from sage.groups.group import AlgebraicGroup
from sage.matrix.constructor import Matrix
from sage.matrix.constructor import Matrix as matrix
from sage.matrix.matrix_space import MatrixSpace
from sage.misc.cachefunc import cached_method
from sage.misc.misc_c import prod
from sage.misc.persist import db
from sage.misc.sage_eval import sage_eval
from sage.misc.timing import walltime
from sage.misc.verbose import verbose
from sage.modular.arithgroup.congroup_sl2z import SL2Z
from sage.modules.fg_pid.fgp_module import FGP_Module
from sage.modules.free_module import FreeModule_generic
from sage.modules.free_module_element import free_module_element as vector
from sage.plot.hyperbolic_arc import hyperbolic_arc
from sage.plot.hyperbolic_polygon import hyperbolic_polygon, hyperbolic_triangle
from sage.plot.plot import plot
from sage.plot.point import point2d
from sage.repl.rich_output.pretty_print import show
from sage.rings.complex_mpfr import ComplexField
from sage.rings.infinity import Infinity
from sage.rings.integer_ring import Z as ZZ
from sage.rings.number_field.number_field import NumberField, QuadraticField
from sage.rings.padics.factory import Qp
from sage.rings.polynomial.polynomial_ring_constructor import PolynomialRing
from sage.rings.qqbar import AA
from sage.rings.rational_field import Q as QQ
from sage.rings.real_mpfr import RR, RealField
from sage.structure.element import MultiplicativeGroupElement
from sage.structure.sage_object import SageObject, load, save

from .arithgroup_generic import ArithGroup_generic, ArithGroup_matrix_generic
from .mixed_extension import get_word_rep_fast
from .quatorder import QuaternionAlgebraPari
from .util import *


def _select_backend(magma, backend):
    r"""
    The backend for quaternion arithmetic: ``'pari'`` (default when no Magma
    session is given) or ``'magma'``.
    """
    if backend is None:
        backend = "pari" if magma is None else "magma"
    if backend not in ("pari", "magma"):
        raise ValueError("backend must be 'pari' or 'magma'")
    if backend == "magma" and magma is None:
        raise ValueError("The magma backend needs a Magma session")
    return backend


def hyperbolic_distance(alpha, beta):
    x1, y1 = alpha.real(), alpha.imag()
    x2, y2 = beta.real(), beta.imag()
    return acosh(1 + ((x2 - x1) ** 2 + (y2 - y1) ** 2) / (2 * y1 * y2))


def geodesic_circle(alpha, beta, return_equation=True):
    r"""
    From a picture (pg 79) in "Hyperbolic Geometry",
    in an article Cannon, Floyd, Kenyon, Parry
    """
    K = alpha.parent() if not is_infinity(alpha) else beta.parent()

    if is_infinity(alpha):
        alpha, beta = beta, alpha
    if is_infinity(beta) or (alpha.real() - beta.real()).abs() < 10**-10:
        x, y = PolynomialRing(K, 2, names="x,y").gens()
        return x - alpha.real() if return_equation is True else (alpha.real(), Infinity)

    z0 = (alpha + beta) / 2
    z1 = (beta - alpha) * K(-1).sqrt()
    t = -z0.imag() / z1.imag()
    C = z0 + z1 * t
    # verbose('z0 = %s, z1 = %s, t = %s, C = %s'%(z0, z1, t, C))
    assert C.imag().abs() < 10**-10, C
    try:
        r2 = (alpha - C).norm()
    except AttributeError:
        r2 = (alpha - C) ** 2
    x, y = PolynomialRing(C.parent(), 2, names="x,y").gens()
    return (
        (x - C.real()) ** 2 + y**2 - r2 if return_equation is True else (C.real(), r2)
    )


def is_in_open_interval(x, a, b, eps=10**-10):
    a, b = sorted([a, b])
    if b is Infinity:
        return x - a > eps
    else:
        return x > a + eps and x < b - eps


def perturb_point_on_arc(x1, x2, z, r):
    r"""
    Two points of the geodesic through ``x1`` and ``x2``, on either side of
    its point ``z``, at a distance of about ``r * imag(z)^2`` from ``z``; the
    one with the larger real part first.

    The points are found by moving the real part of ``z``. On a nearly vertical
    geodesic (a circle of huge radius) that move may leave the circle; then
    they are found by moving along the circle instead (same Euclidean step).

    TESTS::

        sage: from darmonpoints.arithgroup import perturb_point_on_arc, geodesic_circle
        sage: CC = ComplexField(100)
        sage: x1, x2 = CC(0.3995910306, 2.1742750611), CC(0.3998280809, 0.0189087006)
        sage: c, r2 = geodesic_circle(x1, x2, False)
        sage: z = CC(0.39978596686898815, (r2 - (0.39978596686898815 - c)^2).sqrt())
        sage: z1, z2 = perturb_point_on_arc(x1, x2, z, 10^-3)
        sage: [((w.real() - c)^2 + w.imag()^2 - r2).abs() < 10^-8 for w in (z1, z2)]
        [True, True]
        sage: z1.real() > z2.real(), (z1 - z).abs() < 10^-3, (z2 - z).abs() < 10^-3
        (True, True, True)
    """
    RR = z.real().parent()
    r = RR(r)
    center, r2 = geodesic_circle(x1, x2, False)
    ans = []
    CC = z.parent()
    rnorm = r * (z.imag() ** 2)
    if r2 is Infinity:
        ans.append(CC(RR(z.real()), RR(z.imag() + rnorm)))
        ans.append(CC(RR(z.real()), RR(z.imag() - rnorm)))
        return ans
    y2s = [
        r2 - (z.real() + rnorm - center) ** 2,
        r2 - (z.real() - rnorm - center) ** 2,
    ]
    if all(y2 >= 0 for y2 in y2s):
        ans.append(CC(RR(z.real() + rnorm), RR(y2s[0].sqrt())))
        ans.append(CC(RR(z.real() - rnorm), RR(y2s[1].sqrt())))
        return ans
    # Nearly vertical geodesic: move along the circle, by the angle rnorm / radius
    center, radius = RR(center), RR(r2).sqrt()
    theta = (CC(z) - center).arg()
    delta = RR(rnorm) / radius
    for t in (theta - delta, theta + delta):
        ans.append(CC(center + radius * t.cos(), radius * t.sin()))
    return ans


def intersect_geodesic_arcs(x1, x2, y1, y2):
    r"""
    TESTS::

        sage: from darmonpoints.arithgroup import intersect_geodesic_arcs
        sage: intersect_geodesic_arcs(1,3,2,4)
        1/2*I*sqrt(3) + 5/2
        sage: print(intersect_geodesic_arcs(-1, 1, 0, AA(-1).sqrt()))
        None
        sage: intersect_geodesic_arcs(-1, 1, 0, 2*AA(-1).sqrt())
        I
        sage: intersect_geodesic_arcs(-3, 3, 2*AA(-1).sqrt(), Infinity)
        3*I
    """
    # verbose('Entering intersect_geodesic_arcs')
    e1 = geodesic_circle(x1, x2)
    e2 = geodesic_circle(y1, y2)
    if e2.degree() == 1:  # e2 is a line
        e1, e2 = e2, e1
        x1, x2, y1, y2 = y1, y2, x1, x2
    if e1.degree() == 1:  # e1 is a line
        if e2.degree() == 1:  # Both are lines!
            # verbose('Done intersect_geodesic_arcs')
            return None
        alpha = -e1.constant_coefficient()  # x-coordinate of intersection
        x, y = e2.parent().gens()
        y_squared = -e2.subs(
            {x: alpha}
        ).constant_coefficient()  # y-coordinate of intersection, squared
        if y_squared < 0:
            # verbose('Done intersect_geodesic_arcs')
            return None
        else:
            yy = y_squared.sqrt()
            if is_in_open_interval(
                yy, imag_part(x1), imag_part(x2), 0
            ) and is_in_open_interval(alpha, real_part(y1), real_part(y2), 0):
                # verbose('Done intersect_geodesic_arcs')
                return alpha + yy * AA(-1).sqrt()
            else:
                # verbose('Done intersect_geodesic_arcs')
                return None
    e = e1 - e2
    x, y = e.parent().gens()
    xx = -e.constant_coefficient() / e.monomial_coefficient(x)
    x, y = e1.parent().gens()
    y_squared = -e1.subs({x: xx}).constant_coefficient()
    if y_squared < 0:
        # verbose('Done intersect_geodesic_arcs')
        return None
    if is_in_open_interval(xx, real_part(x1), real_part(x2), 0) and is_in_open_interval(
        xx, real_part(y1), real_part(y2), 0
    ):
        yy = y_squared.sqrt()
        # verbose('Done intersect_geodesic_arcs')
        return xx + yy * AA(-1).sqrt()
    else:
        # verbose('Done intersect_geodesic_arcs')
        return None


def sorted_ideal_endpoints(geodesic):
    r"""
    Determine the ideal (boundary) endpoints of the complete
    hyperbolic geodesic corresponding to ``geodesic``.

    OUTPUT:

    - a list of 2 boundary points

    """

    start = geodesic._start.coordinates()
    end = geodesic._end.coordinates()
    [x1, x2] = [real_part(k) for k in [start, end]]
    [y1, y2] = [imag_part(k) for k in [start, end]]
    M = geodesic._model
    # infinity is the first endpoint, so the other ideal endpoint
    # is just the real part of the second coordinate
    if is_infinity(start):
        return [M.get_point(start), M.get_point(x2)]
    # Same idea as above
    if is_infinity(end):
        return [M.get_point(x1), M.get_point(end)]
    # We could also have a vertical line with two interior points
    if x1 == x2:
        if y1 < y2:
            return [M.get_point(x1), M.get_point(Infinity)]
        else:
            return [M.get_point(Infinity), M.get_point(x1)]
    # Otherwise, we have a semicircular arc in the UHP
    c = ((x1 + x2) * (x2 - x1) + (y1 + y2) * (y2 - y1)) / (2 * (x2 - x1))
    r = ((c - x1) ** 2 + y1**2).sqrt()
    if x1 < x2:
        return [M.get_point(c - r), M.get_point(c + r)]
    else:
        return [M.get_point(c + r), M.get_point(c - r)]


def moebius_transform(A, z):
    r"""
    Given a matrix ``A`` in `GL(2, \CC)` and a point ``z`` in the complex
    plane return the Moebius transformation action of ``A`` on ``z``.

    INPUT:

    - ``A`` -- a `2 \times 2` invertible matrix over the complex numbers
    - ``z`` -- a complex number or infinity

    OUTPUT:

    - a complex number or infinity
    """
    if A.ncols() == 2 and A.nrows() == 2 and A.det() != 0:
        (a, b, c, d) = A.list()
        if is_infinity(z):
            if c == 0:
                return Infinity
            return a / c
        if a * d - b * c < 0:
            w = z.conjugate()  # Reverses orientation
        else:
            w = z
        if c * z + d == 0:
            return Infinity
        return (a * w + b) / (c * w + d)
    raise TypeError(
        "A must be an invertible 2x2 matrix over the"
        " complex numbers or a symbolic ring"
    )


def angle_sign(left, right):  # UHP
    r"""
    Return the angle between any two given completed geodesics if
    they intersect.
    """
    (p1, p2) = (k.coordinates() for k in sorted_ideal_endpoints(left))
    (q1, q2) = (k.coordinates() for k in sorted_ideal_endpoints(right))
    if not is_infinity(p1) and not is_infinity(p2):  # geodesic not a straight line
        # So we send it to the geodesic with endpoints [0, oo]
        T = HyperbolicGeodesicUHP._crossratio_matrix(p1, (p1 + p2) / 2, p2)
    else:
        # geodesic is a straight line, so we send it to the geodesic
        # with endpoints [0,oo]
        if is_infinity(p1):
            T = HyperbolicGeodesicUHP._crossratio_matrix(p1, p2 + 1, p2)
        else:
            T = HyperbolicGeodesicUHP._crossratio_matrix(p1, p1 + 1, p2)
    # b1 and b2 are the endpoints of the image of right
    if T.determinant().sign() < 0:
        q1, q2 = q2, q1
    b1, b2 = (moebius_transform(T, k) for k in [q1, q2])
    # If right is now a straight line...
    if is_infinity(b1) or is_infinity(b2):
        # then since they intersect, they are equal
        return ZZ(0)
    assert b1 * b2 < 0
    return ZZ(b1.sign())


class ArithGroup_fuchsian_generic(ArithGroup_generic):
    def _init_geometric_data_pari(self, **kwargs):
        r"""
        Fundamental domain, presentation and word problem through Rickards'
        library (see :mod:`darmonpoints.afuch`).
        """
        bitprec = kwargs.get("afuch_prec", 128)
        dat = self._QA.fuchsian_group_data(self._O_mat, bitprec=bitprec)
        self._afuch_data = dat
        self.pi = 4 * RealField(800)(1).arctan()
        self._fundom_center = dat["center"]
        self._fundamental_domain = [
            ComplexField(1000)(z.real(), z.imag()) for z in dat["vertices"]
        ]
        self.Ugens = list(dat["gens"])
        self.F_unit_offset = len(self.Ugens)
        sides = dat["side_elements"]
        self.ngquats = ZZ(len(sides))
        # The side pairing elements are closed under inverses
        self.gquats = [None] + sides
        emb = self.get_archimedean_embedding(1000)
        self.embgquats = [None] + [emb(g) for g in sides]
        self.minus_one_long = [len(self.Ugens) + 1]
        self.Ugens.append(self.B(-1))
        self._gens = [
            self.element_class(self, quaternion_rep=g, word_rep=[i + 1], check=False)
            for i, g in enumerate(self.Ugens)
        ]
        temp_relation_words = list(dat["relations"]) + [
            [len(self.Ugens), len(self.Ugens)]
        ]
        self._relation_words = []
        for rel in temp_relation_words:
            sign = multiply_out(rel, self.Ugens, self.B.one())
            if sign == 1 or "P" in self._grouptype:
                self._relation_words.append(rel)
            else:
                assert sign == -1
                newrel = rel + self.minus_one_long
                assert multiply_out(newrel, self.Ugens, self.B.one()) == 1
                self._relation_words.append(newrel)

    def _get_word_rep_pari(self, delta):
        if not self._is_in_order(delta):
            raise RuntimeError("delta (= %s) is not in order!" % delta)
        ans = self._QA.word_problem(self._afuch_data["X"], delta)
        if "P" not in self._grouptype:
            if multiply_out(ans, self.Ugens, self.B.one()) != delta:
                ans = ans + self.minus_one_long
        return reduce_word_tietze(ans)

    def _find_fundom_rep_pari(self, z0_H, max_iters=1000):
        r"""
        Return ``t0, g`` with ``g * t0 = z0_H`` and ``t0`` in the fundamental
        domain, by reducing towards the centre of the (Dirichlet) domain.
        """
        CC = z0_H.parent()
        emb = self.get_archimedean_embedding(CC.precision())
        p = CC(self._fundom_center)
        pc = p.conjugate()
        sides = self.gquats[1:]
        embsides = [emb(g) for g in sides]

        def dist(z):  # monotone in the hyperbolic distance to p
            return ((z - p) / (z - pc)).abs()

        z = z0_H
        delta = self.B.one()
        for _ in range(max_iters):
            dz = dist(z)
            best = None
            for g, m in zip(sides, embsides):
                w = act_flt(m, z)
                dw = dist(w)
                if dw < dz * (1 - 10 ** (-20)):
                    best, dz, zbest = g, dw, w
            if best is None:
                return z, delta**-1
            z = zbest
            delta = best * delta
        raise RuntimeError("Reached maximum number of iterations (%s)" % max_iters)

    @cached_method
    def get_embgquats_twisted(self, P=None):
        if P is None:
            CC = ComplexField(800)
            P = CC(90) / CC(100) * CC.gen()
        Pconj = P.conjugate()
        m = Matrix([[Pconj, -P], [1, -1]])
        madj = m.adjugate()
        return [None] + [tuple((madj * o * m).list()) for o in self.embgquats[1:]]

    def get_word_rep(self, delta, P=None):  # fuchsian generic
        if self._is_pari_backend():
            return self._get_word_rep_pari(delta)
        while True:
            try:
                return get_word_rep_fast(self, delta, P)  # DEBUG
            except KeyboardInterrupt:
                print("")
                print(delta)
                print("Press C-c again to really interrupt...")
                sleep(5)

        delta0 = delta.parent()(delta)
        ngquats = self.ngquats
        embgammas = self.embgquats
        gammas = self.gquats
        fdargs = self.fdargs
        findex = self.findex

        if not self._is_in_order(delta):
            raise RuntimeError("delta (= %s) is not in order!" % delta)
        B = delta.parent()
        CC = ComplexField(800)
        if P is None:
            P = CC(90) / CC(100) * CC.gen()
        emb = self.get_archimedean_embedding(1000)
        pi = self.pi
        ans = []
        oldji = 0
        z0 = act_flt_in_disc(emb(delta), CC(0), P)
        while not delta.is_one() and not (-delta).is_one():
            az0 = CC(z0).argument()
            if az0 < fdargs[0]:
                az0 += 2 * pi
            if az0 > fdargs[-1]:
                ji = findex[0]
                embgg = embgammas[ji]
                if act_flt_in_disc(embgg, z0, P).abs() >= z0.abs():
                    ji = findex[1]
            else:
                i = next((j for j, fda in enumerate(fdargs) if az0 < fda))
                ji = findex[i + 1]
            embgg = embgammas[ji]
            gg = gammas[ji]

            z0 = act_flt_in_disc(embgg, z0, P)
            delta = gg * delta
            if ji == -oldji:  # had a choice, need to pick the other
                z0abs = z0.abs()
                ji = next(
                    (
                        j
                        for j in list(range(-ngquats, 0)) + list(range(1, ngquats + 1))
                        if j != -oldji
                        and act_flt_in_disc(embgammas[j], z0, P).abs() < z0abs
                    ),
                    -1,
                )
                gg = gammas[ji]
            oldji = ji
            ans.extend(self.translate[ji])
        if "P" not in self._grouptype:
            delta1 = multiply_out(ans, self.Ugens, self.B.one())
            if delta1 != delta:
                ans.extend(self.minus_one_long)
        ans = reduce_word_tietze(ans)
        return ans

    def magma_word_problem(self, Gm, x):
        r"""
        Given a quaternion x, finds its decomposition in terms of the generators

        INPUT: x can be a list/vector of integers (giving the quaternion in terms of the basis for the order,
        or x can be a quaternion, in which case the conversion is done in the function.

        OUTPUT: A list representing a word in the generators
        """
        x0 = x
        # If x is a quaternion, find the expression in the generators.
        if x in self.B:  # .parent() is self.O or x.parent() is self.B:
            x = quaternion_to_magma_quaternion(self._B_magma, self.B(x))
        else:
            if len(x) != 4:
                raise ValueError("x (=%s) should be a list of length 4" % x)
            x = quaternion_to_magma_quaternion(
                self._B_magma,
                self.B(sum(a * b for a, b in zip(self._get_O_basis(), x))),
            )
        x_magma = Gm(x)
        V = self.magma.WordProblem(x_magma).ElementToSequence()._sage_()
        delta1 = self.B.one()
        for v in V:
            delta1 = (
                delta1 * self.Ugens[v - 1] if v > 0 else delta1 * self.Ugens[-v - 1]
            )
        if delta1 != x0 and "P" not in self._grouptype:
            V.extend(self.minus_one_long)
        return V

    def draw_mat_list(self, x0, g1, mlist, color="blue"):
        phi = self.get_archimedean_embedding(1000)
        P = hyperbolic_arc(x0, act_flt(phi(g1.quaternion_rep), x0), color="red")
        vlist = self.fundamental_domain()
        for g in mlist:
            new_polygon = [act_flt(phi(g), v) for v in vlist]
            P += hyperbolic_polygon(new_polygon, color=color)
        return P

    def mat_list(self, x1, x2, check_fundom=True):  # generic
        r"""
        Returns a list S of matrices such that the geodesic (x1, x2) is contained in the union
        of the translates s*D (with s in S) of the standard fundamental domain D.
        """
        CC = x1.parent()
        emb = self.get_archimedean_embedding(CC.precision())
        verbose("Calling mat_list with x1 = %s and x2 = %s" % (x1, x2))
        n = 0
        g = 1
        if check_fundom and not self.is_in_fundom(x1):
            t0, g = self.find_fundom_rep(x1)
            x1, x2 = t0, act_flt(emb(self(g**-1).quaternion_rep), x2)

        # Here we can assume that x1 is in the fundamental domain
        if not self.is_in_fundom(x1):
            verbose("x1 is not in the fundamental domain, but we are assuming it is...")
        ans = [self(g)]
        while not self.is_in_fundom(x2):
            intersection_candidates = []
            for i, (v1, v2) in enumerate(self.fundamental_domain_data()):
                z = intersect_geodesic_arcs(v1, v2, x1, x2)
                if z is not None:
                    # We take a perturbation of z to avoid boundary problems
                    eps = 10**-4
                    z1, z2 = perturb_point_on_arc(x1, x2, z, eps)
                    if not self.is_in_fundom(z1):
                        z1, z2 = z2, z1
                    if self.is_in_fundom(z1) and not self.is_in_fundom(z2):
                        intersection_candidates.append(((z1, z2), i, (v1, v2)))
            if len(intersection_candidates) == 0:
                # The geodesic leaves the domain through a vertex: no side is
                # crossed in its interior (intersect_geodesic_arcs tests open
                # arcs). Continue from the point of the geodesic just past
                # the vertex, moved to the domain.
                z2 = self._point_past_vertex(x1, x2)
                assert z2 is not None, "No intersection candidates!!"
                t0, g = self.find_fundom_rep(z2)  # g * t0 = z2
                g = self(g)
                x1 = t0
                x2 = act_flt(emb((g**-1).quaternion_rep), x2)
                verbose("Crossed at a vertex: x1 = %s, x2 = %s" % (x1, x2))
                ans.append(ans[-1] * g)
                continue
            if len(intersection_candidates) > 1:
                verbose(intersection_candidates)
            z1, z2 = intersection_candidates[
                ZZ.random_element(len(intersection_candidates))
            ][0]
            found = False
            for g in self.gquats[1:]:
                t0 = act_flt(emb((self(g) ** -1).quaternion_rep), z2)
                if self.is_in_fundom(t0):
                    assert not found, "Found more than one!"
                    found = True
                    x1 = t0
                    x2 = act_flt(emb((self(g) ** -1).quaternion_rep), x2)
                    verbose("x1 = %s, x2 = %s" % (x1, x2))
                    ans.append(ans[-1] * self(g))
                    break  # DEBUG
            # Returning the matrices found so far would not cover the geodesic
            assert found, "No side pairing moves the geodesic past the side"
        return [o.quaternion_rep for o in ans]

    def _point_past_vertex(self, x1, x2, eps=10**-4, tol=10**-10):
        r"""
        The point of the geodesic arc from ``x1`` to ``x2`` just past the
        vertex of the fundamental domain that lies on it, or ``None`` if no
        vertex lies on it.

        Used by :meth:`mat_list` when the geodesic leaves the fundamental
        domain through a vertex. This happens, for instance, when the geodesic
        is the axis of a hyperbolic element and goes through an elliptic
        point that is a vertex of the domain. Then neither of the two sides
        at the vertex is crossed in its interior.

        The vertex ``v`` chosen is the one with the smallest
        `d(x_1, v) + d(v, x_2) - d(x_1, x_2)` (hyperbolic distances), which
        vanishes exactly for the points of the arc; it must be below ``tol``.
        The point returned is at distance about ``eps`` from ``v`` (as in
        :func:`perturb_point_on_arc`), on the side of ``x2``.

        TESTS:

        Only ``fundamental_domain`` is used; here it is the triangle with
        vertices `\rho - 1`, `\rho = (1 + \sqrt{-3})/2` and `10i`::

            sage: from types import SimpleNamespace
            sage: from darmonpoints.arithgroup import ArithGroup_fuchsian_generic, geodesic_circle
            sage: CC = ComplexField(100)
            sage: rho = (1 + CC(-3).sqrt()) / 2
            sage: G = SimpleNamespace(fundamental_domain=lambda: [rho - 1, rho, CC(0, 10)])
            sage: past = ArithGroup_fuchsian_generic._point_past_vertex
            sage: past(G, CC(0.1, 2), CC(0.2, 3)) is None  # no vertex on this arc
            True
            sage: x1 = CC(0.2, 2)
            sage: c, r2 = geodesic_circle(x1, rho, False)
            sage: x2 = CC(c + (r2 - 0.01).sqrt(), 0.1)  # on the geodesic of x1 and rho, past rho
            sage: z = past(G, x1, x2)
            sage: (z - rho).abs() < 10^-3, z.real() > rho.real()
            (True, True)
            sage: c, r2 = geodesic_circle(x1, x2, False); ((z.real() - c)^2 + z.imag()^2 - r2).abs() < 10^-20
            True
        """
        CC = x1.parent()

        def dist(a, b):
            return (1 + (a - b).norm() / (2 * a.imag() * b.imag())).arccosh()

        d12 = dist(x1, x2)
        best = None
        for v in self.fundamental_domain():
            v = CC(v)
            defect = dist(x1, v) + dist(v, x2) - d12
            if best is None or defect < best[0]:
                best = (defect, v)
        if best is None or best[0] > tol:
            return None
        z1, z2 = perturb_point_on_arc(x1, x2, best[1], eps)
        if dist(z1, x2) < dist(z2, x2):
            z1, z2 = z2, z1
        return z2

    def _fix_sign(self, x, N):
        r"""
        Multiply ``x`` by a unit of the order, if needed, so that its reduced
        norm has the right sign at the split real place: the sign of ``N``
        over `\QQ`, and positive (so `\mathrm{nrd}(x)` is totally positive)
        over totally real fields of higher degree.

        At the ramified real places the reduced norm is always positive, so
        this pins down `\mathrm{nrd}(x)` up to totally positive units, and
        therefore the Hecke operators `T_\ell`, which commute with the
        involution at infinity. Without this, `T_\ell` could be composed with
        that involution depending on the element of norm `\ell` found (and
        on the sign of the chosen generator of `\ell`).
        """
        if self.F.signature()[1] == 1 or self.F.signature()[0] == 0:
            return x
        elif self.F.signature()[0] > 1:
            self.get_archimedean_embedding(200)
            v = self.F_into_RR  # the split real place
            if v(x.reduced_norm()) > 0:
                return x
            x = x * self._unit_negative_at_split_place()
            if v(x.reduced_norm()) < 0:
                raise RuntimeError("Error in fix_sign")
            return x
        emb = self.F.embeddings(RealField(800))[0]
        try:
            N = N.gens_reduced()[0]
        except AttributeError:
            pass
        if emb(x.reduced_norm()).sign() != emb(N).sign():
            x = x * self.non_positive_unit()
        if emb(x.reduced_norm()).sign() != emb(N).sign():
            raise RuntimeError("Error in fix_sign")
        return x

    @cached_method
    def _unit_negative_at_split_place(self):
        r"""
        An element of the order whose reduced norm is a unit of the base
        field, negative at the split real place (and positive at the ramified
        ones, as all reduced norms).
        """
        F = self.F
        self.get_archimedean_embedding(200)
        v = self.F_into_RR

        # The reduced norm generates the unit ideal and is negative at v.
        # (The norms of such elements are only determined up to squares of
        # units, so this is tested directly rather than against chosen units.)
        def good(x):
            n = x.reduced_norm()
            return n != 0 and v(n) < 0

        if self._is_pari_backend():
            x = self._QA.search_elements_of_norm(self._O_mat, F(1), good)
            if x is None:
                raise RuntimeError(
                    "No element of the order of norm a unit negative at the split place"
                )
            return x
        # Magma backend: brute force on the Z-basis of the order
        basis = self._get_O_basis()
        one = F.ideal(1)
        M = 0
        while True:
            M += 1
            for a0, an in product(
                range(M), product(range(-M + 1, M), repeat=len(basis) - 1)
            ):
                cand = sum(
                    (ai * bi for ai, bi in zip([a0] + list(an), basis)), self.B(0)
                )
                if good(cand) and F.ideal(cand.reduced_norm()) == one:
                    return cand

    def find_fundom_rep(
        self, z0_H, v0=None, return_alternative=False, max_iters=100
    ):  # generic -- Take z0 to the fundamental domain
        r"""
        Returns t0 and g such that g * t0 = z0_H, and t0 is in the fundamental domain
        """
        if self._is_pari_backend():
            if z0_H.imag() < 0:
                raise ValueError("z0_H must be in the upper half plane")
            t0, g = self._find_fundom_rep_pari(z0_H)
            if return_alternative:
                return (t0, g), (t0, g)
            return t0, g
        B = self.B
        CC = z0_H.parent()
        if z0_H.imag() < 0:
            raise ValueError("z0_H must be in the upper half plane")
        verbose("Moving z0_H = %s to fundamental domain" % z0_H)
        emb = self.get_archimedean_embedding(CC.precision())
        P = CC(90) / CC(100) * CC.gen()
        Pconj = P.conjugate()
        z0 = (z0_H - P) / (z0_H - Pconj)
        ngquats = self.ngquats
        gammas = self.gquats
        embgammas = self.embgquats
        findex = self.findex
        fdargs = self.fdargs
        wd = []
        oldji = 0
        oldgg = B.one()
        gg = B.one()
        embgg = embgammas[1] ** 0
        delta = B.one()
        n_iters = 0
        t0 = z0_H
        t1 = z0_H
        while not self.is_in_fundom(t0) and not self.is_in_fundom(t1):
            n_iters += 1
            if n_iters >= max_iters:
                raise RuntimeError(
                    "Reached maximum number of iterations (%s)" % max_iters
                )
            az0 = CC(z0).argument()
            if az0 < fdargs[0]:
                az0 += 2 * self.pi
            if az0 > fdargs[-1]:
                ji = findex[0]
                embgg = embgammas[ji]
                if act_flt_in_disc(embgg, z0, P).abs() >= z0.abs():
                    ji = findex[1]
                    embgg = embgammas[ji]
            else:
                i = next((j for j, fda in enumerate(fdargs) if az0 <= fda), None)
                ji = findex[i + 1]
                embgg = embgammas[ji]

            if ji is not None and ji == -oldji:
                my_range = list(range(-ngquats, 0)) + list(range(1, ngquats + 1))
                ji = next(
                    (
                        j
                        for j in my_range
                        if j != -oldji
                        and act_flt_in_disc(embgammas[j], z0, P).abs() <= z0.abs()
                    ),
                    None,
                )
            if ji is None or gammas[ji] * oldgg == -1:
                break
            else:
                embgg = embgammas[ji]
            gg = gammas[ji]
            delta = gg * delta
            z0 = act_flt_in_disc(embgg, z0, P)
            oldji, oldgg = ji, gg
            wd.append(gg)
            verbose("New g = %s\t delta = %s\t z0=%s" % (gg, delta, z0))
            t0 = act_flt(emb(self(delta).quaternion_rep), z0_H)
            t1 = act_flt(emb(self(wd[-1] ** -1 * delta).quaternion_rep), z0_H)
        delta_inv = delta**-1
        if return_alternative:
            return (t0, delta_inv), (t1, delta_inv * wd[-1])
        else:
            if self.is_in_fundom(t0) or self.is_in_fundom_boundary(t0):
                return t0, delta_inv
            else:
                assert self.is_in_fundom(t1) or self.is_in_fundom_boundary(t1)
                return t1, delta_inv * wd[-1]

    def plot_fundamental_domain(self):
        return hyperbolic_polygon(self.fundamental_domain())

    @cached_method
    def fundamental_domain_interior_data(self):  # generic
        # A point inside the fundamental domain.
        P = getattr(self, "_fundom_center", None)
        if P is None:
            P = CC(0, 90.0 / 100.0)
        else:
            P = self._fundamental_domain[0].parent()(P)
        in_interior = {}
        for v1, v2 in self.fundamental_domain_data():
            center, r2 = geodesic_circle(v1, v2, False)
            in_interior[(v1, v2)] = (
                center,
                r2,
                ((P - center).norm() < r2),
            )  # The last argument encodes whether one needs to take the exterior or the interior of the geodesic circle.
        return in_interior

    @cached_method
    def fundamental_domain(self):
        return self._fundamental_domain

    @cached_method
    def fundamental_domain_data(self):
        fdom = self.fundamental_domain()
        ans = [(fdom[i], fdom[i + 1]) for i in range(len(fdom) - 1)]
        ans.append((fdom[-1], fdom[0]))
        return ans

    def is_in_fundom(self, z):
        in_interior_data = self.fundamental_domain_interior_data()
        for v1, v2 in self.fundamental_domain_data():
            center, r2, in_interior = in_interior_data[(v1, v2)]
            if ((z - center).norm() < r2) != in_interior:
                return False
        return True

    def is_in_fundom_interior(self, z, tol=None):
        in_interior_data = self.fundamental_domain_interior_data()
        if tol is None:
            tol = 10**-5
        for v1, v2 in self.fundamental_domain_data():
            center, r2, in_interior = in_interior_data[(v1, v2)]
            if in_interior:
                if r2 - (z - center).norm() < tol:
                    return False
            else:
                if ((z - center).norm() - r2) < tol:
                    return False
        return True

    def is_in_fundom_exterior(self, z, tol=None):
        return not (
            self.is_in_fundom_interior(z, tol) or self.is_in_fundom_boundary(z, tol)
        )

    def is_in_fundom_boundary(self, z, tol=None):
        in_interior_data = self.fundamental_domain_interior_data()
        if tol is None:
            tol = 10**-5
        for v1, v2 in self.fundamental_domain_data():
            center, r2, in_interior = in_interior_data[(v1, v2)]
            if (r2 - (z - center).norm()).abs() < tol:
                if is_in_open_interval(z.real(), v1.real(), v2.real(), 0):
                    return True
        return False

    @cached_method
    def get_archimedean_embedding(self, prec):
        r"""
        Returns an embedding of the quaternion algebra
        into the algebra of 2x2 matrices with coefficients in `RR`.

        INPUT:

        - prec -- Integer. The precision of the splitting.

        """
        mats = self._splitting_at_infinity(prec)
        phi = self.F_into_RR
        return lambda q: sum(phi(o) * m for o, m in zip(q.coefficient_tuple(), mats))

    @cached_method
    def _splitting_at_infinity(self, prec):
        r"""
        Finds an embedding of the quaternion algebra
        into the algebra of 2x2 matrices with coefficients in `\RR`.

        INPUT:

        - prec -- Integer. The precision of the splitting.

        OUTPUT:

        - Matrices I, J, K giving the splitting.

        """
        if prec > self._prec_inf and self._is_pari_backend():
            phi, (one, II, JJ, KK) = self._QA.splitting_at_infinity(prec)
            self._prec_inf = prec
            self._11_inf, self._II_inf, self._JJ_inf, self._KK_inf = one, II, JJ, KK
            self.F_into_RR = phi
            if self.F is not QQ:
                self.rimg = phi(self.F.gen())
        elif prec > self._prec_inf:
            wtime = walltime()
            verbose("Calling MatrixRing...")
            B_magma = self._B_magma
            f = self.magma.FuchsianMatrixRepresentation(
                B_magma.name(), Precision=prec, nvals=1
            )
            verbose("Spent %s seconds in MatrixRing" % walltime(wtime))
            RR = RealField(prec)
            self._prec_inf = prec
            v = f.Image(B_magma.gen(1)).Vector()
            self._II_inf = matrix(RR, 2, 2, [v[i + 1]._sage_() for i in range(4)])
            v = f.Image(B_magma.gen(2)).Vector()
            self._JJ_inf = matrix(RR, 2, 2, [v[i + 1]._sage_() for i in range(4)])
            v = f.Image(B_magma.gen(3)).Vector()
            self._KK_inf = matrix(RR, 2, 2, [v[i + 1]._sage_() for i in range(4)])
            self._11_inf = matrix(RR, 2, 2, 1)

            RR = RealField(prec)
            rimg = f.Image(
                B_magma(sage_F_elt_to_magma(B_magma.BaseRing(), self.F.gen()))
            ).Vector()
            rimg_matrix = matrix(RR, 2, 2, [rimg[i + 1]._sage_() for i in range(4)])
            assert rimg_matrix.is_scalar()
            rimg = rimg_matrix[0, 0]
            self.rimg = rimg
            self.F_into_RR = self.F.hom([rimg], check=False)

        return self._11_inf, self._II_inf, self._JJ_inf, self._KK_inf


class ArithGroup_rationalquaternion(ArithGroup_fuchsian_generic):
    def __init__(
        self,
        discriminant,
        level,
        info_magma=None,
        grouptype=None,
        magma=None,
        compute_presentation=True,
        **kwargs,
    ):
        if grouptype is None:
            grouptype = "PSL2"
        assert grouptype in [
            "SL2",
            "PSL2",
            "PGL2",
        ]  # Need to find how to return the other groups with Voight's algorithm
        self._grouptype = grouptype
        self._compute_presentation = compute_presentation
        self.magma = magma
        self._backend = _select_backend(magma, kwargs.pop("backend", None))
        self.F = QQ
        if isinstance(discriminant, list) or isinstance(discriminant, tuple):
            self.abtuple = discriminant
            self.discriminant = ZZ(
                QuaternionAlgebra(discriminant[0], discriminant[1]).discriminant()
            )
        else:
            self.discriminant = ZZ(discriminant)
        self.level = ZZ(level)

        self._prec_inf = -1

        O_magma = kwargs.pop("O_magma", None)
        intersection = kwargs.pop("intersection", None)
        stored_data = kwargs.pop("stored_data", None)
        if stored_data is not None:
            # Rebuild from stored data (see arithgroup_io), without Magma: the
            # layout of the Magma backend, with Magma objects created lazily
            if self._backend == "pari":
                raise ValueError(
                    "Stored groups are rebuilt with the magma backend (pass a LazyMagma)"
                )
            self._restore_from_data(stored_data)
            super().__init__(**kwargs)
            return
        if self._backend == "pari":
            if info_magma is not None:
                self.B = info_magma.B
            elif hasattr(self, "abtuple"):
                self.B = QuaternionAlgebra(QQ, *self.abtuple)
            else:
                self.B = QuaternionAlgebra(self.discriminant)
            assert (
                self.B.discriminant() == self.discriminant
            ), "Error while constructing quaternion algebra"
            self._init_pari_objects(info_magma, O_magma, intersection)
            self.O = self.B.quaternion_order(self._get_O_basis())
            if self._compute_presentation:
                self._init_geometric_data(**kwargs)
            super().__init__(**kwargs)
            return
        self._init_magma_objects(info_magma, O_magma)

        self.B = QuaternionAlgebra(
            (self._B_magma.gen(1) ** 2)._sage_(), (self._B_magma.gen(2) ** 2)._sage_()
        )
        assert (
            self.B.discriminant() == self.discriminant
        ), "Error while constructing quaternion algebra"
        self.O = self.B.quaternion_order(
            [
                self.B(
                    [
                        QQ(self._O_magma.ZBasis()[n + 1].Vector()[m + 1])
                        for m in range(4)
                    ]
                )
                for n in range(4)
            ]
        )
        if self._compute_presentation:
            self._init_geometric_data(**kwargs)
        super().__init__(**kwargs)

    def _repr_(self):
        return (
            "Arithmetic Group attached to rational quaternion algebra, disc = %s, level = %s"
            % (self.discriminant, self.level)
        )

    # The Magma objects. For a group rebuilt from stored data they are only created (in its
    # magma session, see arithgroup_io.LazyMagma) when some computation needs them.
    def _magma_object(name):
        key = "_magma_object" + name

        def fget(self):
            try:
                return self.__dict__[key]
            except KeyError:
                pass
            if "_stored_data" not in self.__dict__:
                raise AttributeError(name)
            self._init_magma_objects_from_stored()
            return self.__dict__[key]

        def fset(self, value):
            self.__dict__[key] = value

        def fdel(self):
            self.__dict__.pop(key, None)

        return property(fget, fset, fdel)

    _B_magma = _magma_object("_B_magma")
    _O_magma = _magma_object("_O_magma")
    _Omax_magma = _magma_object("_Omax_magma")
    _F_magma = _magma_object("_F_magma")
    _D_magma = _magma_object("_D_magma")
    del _magma_object

    def _init_magma_objects_from_stored(self):
        verbose("Creating the Magma objects of a group rebuilt from stored data")
        QQ_magma = self.magma.RationalsAsNumberField()
        a, b = self.B.invariants()
        B_magma = self.magma.QuaternionAlgebra("%s" % QQ_magma.name(), a, b)
        self._B_magma = B_magma
        self._Omax_magma = self.magma.Order(
            [B_magma(list(o)) for o in self._stored_Omax_basis]
        )
        self._O_magma = self.magma.Order([B_magma(list(o)) for o in self._stored_O_basis])
        self._F_magma = B_magma.BaseRing()
        self._D_magma = self.magma.UnitDisc(Precision=1000)

    def _restore_from_data(self, data):
        r"""
        Set the attributes of the group from the data of arithgroup_io.export_arithgroup.
        """
        from .arithgroup_io import (
            decode_complex,
            decode_quaternion,
            decode_rational,
            decode_real,
            decode_real_matrix,
        )

        self._stored_data = data
        a, b = [decode_rational(x) for x in data["abtuple"]]
        self.B = QuaternionAlgebra(a, b)
        if self.B.discriminant() != self.discriminant:
            raise ValueError("Error while constructing quaternion algebra")
        B = self.B
        self._stored_O_basis = [decode_quaternion(B, v) for v in data["O_basis"]]
        self._stored_Omax_basis = [decode_quaternion(B, v) for v in data["Omax_basis"]]
        # An ideal of ZZ, as computed by order_discriminant from the Magma order
        self._stored_order_discriminant = ZZ.ideal(ZZ(data["order_discriminant"]))
        self.O = B.quaternion_order(self._stored_O_basis)

        # The splitting at infinity, set before anything calls _splitting_at_infinity
        split = data["splitting_at_infinity"]
        prec = int(split["prec"])
        RRp = RealField(prec)
        self._II_inf = decode_real_matrix(split["I"], prec)
        self._JJ_inf = decode_real_matrix(split["J"], prec)
        self._KK_inf = decode_real_matrix(split["K"], prec)
        self._11_inf = matrix(RRp, 2, 2, 1)
        self.rimg = RRp(1)
        self.F_into_RR = self.F.hom([self.rimg], check=False)
        self._prec_inf = prec

        self.pi = 4 * RealField(800)(1).arctan()
        self._fundamental_domain = [decode_complex(v) for v in data["fundamental_domain"]]
        self.Ugens = [decode_quaternion(B, v) for v in data["Ugens"]]
        self.Uside = [decode_quaternion(B, v) for v in data["Uside"]]
        self.F_unit_offset = ZZ(data["F_unit_offset"])
        self.ngquats = ZZ(data["ngquats"])
        self.gquats = [None] + [decode_quaternion(B, v) for v in data["gquats"]]
        self.findex = [ZZ(i) for i in data["findex"]]
        self.fdargs = [decode_real(v) for v in data["fdargs"]]
        self.minus_one_long = [ZZ(i) for i in data["minus_one_long"]]
        self.translate = [None] + [[ZZ(i) for i in w] for w in data["translate"]]
        self.translate_inv = [None] + [
            [-o for o in reversed(trans)] for trans in self.translate[1:]
        ]
        self._relation_words = [[ZZ(i) for i in w] for w in data["relation_words"]]
        emb = self.get_archimedean_embedding(prec)
        self.embgquats = [None] + [emb(g) for g in self.gquats[1:]]
        self._gens = [
            self.element_class(self, quaternion_rep=g, word_rep=[i + 1], check=False)
            for i, g in enumerate(self.Ugens)
        ]

    def _init_geometric_data(self, **kwargs):  # rationalquaternion
        if self._is_pari_backend():
            # The PARI structure is not picklable; the "filename" cache is not used
            return self._init_geometric_data_pari(**kwargs)
        filename = kwargs.get("filename", None)
        self.pi = 4 * RealField(800)(1).arctan()
        emb = self.get_archimedean_embedding(1000)
        if filename is not None:
            filename += "_ratquat_{quatalg}_{levelnorm}_{grouptype}_{code}.sobj".format(
                quatalg=self.discriminant,
                code=ZZ(hash(self.level)).abs(),
                levelnorm=self.level,
                grouptype=self._grouptype,
            )
            try:
                from sage.misc.persist import load

                geom_dict = load(filename)
                for ky, val in geom_dict.items():
                    setattr(self, ky, val)
                self.embgquats = [None] + [emb(g) for g in self.gquats[1:]]
                self._gens = [
                    self.element_class(
                        self, quaternion_rep=g, word_rep=[i + 1], check=False
                    )
                    for i, g in enumerate(self.Ugens)
                ]
                verbose("Initialized fundamental domain data from file %s" % filename)
                print("Initialized fundamental domain data from file %s" % filename)
                return
            except OSError:
                verbose("Will save fundamental domain data to file %s" % filename)
                print("Will save fundamental domain data to file %s" % filename)
                pass

        Gm = self.magma.FuchsianGroup(self._O_magma.name())
        FDom_magma = Gm.FundamentalDomain()
        self._fundamental_domain = [
            ComplexField(1000)(o.Real().sage(), o.Imaginary().sage())
            for o in FDom_magma
        ]
        Um, m1_magma, m2_magma = Gm.Group(nvals=3)
        self.Ugens = [
            magma_quaternion_to_sage(
                self.B, self._B_magma(m2_magma.Image(Um.gen(n + 1))), self.magma
            )
            for n in range(len(Um.gens()))
        ]

        Uside_magma = Gm.get_magma_attribute("ShimGroupSidepairs")
        mside_magma = Gm.get_magma_attribute("ShimGroupSidepairsMap")

        self.Uside = [
            magma_quaternion_to_sage(
                self.B, self._B_magma(m2_magma.Image(mside_magma.Image(g))), self.magma
            )
            for g in Uside_magma.Generators()
        ]
        self.F_unit_offset = len(self.Ugens)

        # We initialize some attributes by calling this function stupidly
        self.magma.WordProblem(Gm(1))

        gquats_magma = Gm.get_magma_attribute("ShimGroupSidepairsQuats")
        self.ngquats = ZZ(len(gquats_magma[1]))
        verbose("len(gquats) = %s" % self.ngquats)
        self.gquats = translate_into_twosided_list(
            [
                [
                    magma_quaternion_to_sage(
                        self.B,
                        self._B_magma(gquats_magma[i + 1][n + 1].Quaternion()),
                        self.magma,
                    )
                    for n in range(len(gquats_magma[i + 1]))
                ]
                for i in range(2)
            ]
        )
        verbose("...")
        self.embgquats = [None] + [emb(g) for g in self.gquats[1:]]

        self.findex = [
            ZZ(x._sage_()) for x in Gm.get_magma_attribute("ShimGroupSidepairsIndex")
        ]
        self.fdargs = [
            RealField(800)(x._sage_()) for x in Gm.get_magma_attribute("ShimFDArgs")
        ]

        self.minus_one_long = [len(self.Ugens) + 1]
        self.Ugens.append(self.B(-1))
        self.translate = [None] + [
            self.magma_word_problem(Gm, g**-1) for g in self.gquats[1:]
        ]
        self.translate_inv = [None] + [
            [-o for o in reversed(trans)] for trans in self.translate[1:]
        ]

        self._gens = [
            self.element_class(self, quaternion_rep=g, word_rep=[i + 1], check=False)
            for i, g in enumerate(self.Ugens)
        ]
        temp_relation_words = [
            Um.Relations()[n + 1].LHS().ElementToSequence()._sage_()
            for n in range(len(Um.Relations()))
        ] + [[len(self.Ugens), len(self.Ugens)]]
        self._relation_words = []
        for rel in temp_relation_words:
            sign = multiply_out(rel, self.Ugens, self.B.one())
            if sign == 1 or "P" in self._grouptype:
                self._relation_words.append(rel)
            else:
                newrel = rel + self.minus_one_long
                assert multiply_out(newrel, self.Ugens, self.B.one()) == 1
                self._relation_words.append(newrel)

        if filename is not None:
            ans = {}
            ans["B"] = self.B
            ans["O"] = self.O
            ans["_II_inf"] = self._II_inf
            ans["_JJ_inf"] = self._JJ_inf
            ans["_KK_inf"] = self._KK_inf
            ans["_fundamental_domain"] = self._fundamental_domain
            ans["Ugens"] = self.Ugens
            ans["Uside"] = self.Uside
            ans["F_unit_offset"] = self.F_unit_offset
            ans["ngquats"] = self.ngquats
            ans["gquats"] = self.gquats
            ans["findex"] = self.findex
            ans["fdargs"] = self.fdargs
            ans["minus_one_long"] = self.minus_one_long
            ans["translate"] = self.translate
            ans["_relation_words"] = self._relation_words
            from sage.misc.persist import save

            save(ans, filename)
            verbose("Saved to file")

    def _init_magma_objects(
        self, info_magma=None, O_magma=None, intersection=None, **kwargs
    ):  # Rational quaternions
        wtime = walltime()
        verbose("Calling _init_magma_objects...")
        if info_magma is None:
            QQ_magma = self.magma.RationalsAsNumberField()
            ZZ_magma = QQ_magma.MaximalOrder()
            if hasattr(self, "abtuple"):
                self._B_magma = self.magma.QuaternionAlgebra(
                    "%s" % QQ_magma.name(), self.abtuple[0], self.abtuple[1]
                )
            else:
                self._B_magma = self.magma.QuaternionAlgebra(
                    "%s*%s" % (self.discriminant, ZZ_magma.name())
                )
            Omax_magma = kwargs.get("Omax_magma", None)
            if Omax_magma is None:
                self._Omax_magma = self._B_magma.MaximalOrder()
            else:
                self._Omax_magma = self.magma.Order(
                    [self._B_magma(o) for o in Omax_magma]
                )

            if O_magma is None:
                if self.level != ZZ(1):
                    self._O_magma = self._Omax_magma.Order(
                        "%s*%s" % (self.level, ZZ_magma.name())
                    )
                else:
                    self._O_magma = self._Omax_magma
            else:
                self._O_magma = self.magma.Order([self._B_magma(o) for o in O_magma])
            self._D_magma = self.magma.UnitDisc(Precision=1000)
        else:
            ZZ_magma = info_magma._B_magma.BaseRing().Integers()
            self._B_magma = info_magma._B_magma
            self._Omax_magma = info_magma._Omax_magma
            if O_magma is None:
                if intersection is None:
                    if self.level != ZZ(1):
                        # We compute the additional level needed to reach self.level and an Eichler order of that level.
                        missing_level = ZZ(self.level // info_magma.level)
                        missing_order = self._Omax_magma.Order(
                            f"{missing_level}*{ZZ_magma.name()}"
                        )
                        # We intersect the already computed order with the missing_order to get an order of level self.level.
                        self._O_magma = self.magma(
                            f"{info_magma._O_magma.name()} meet {missing_order.name()}"
                        )
                        assert self.magma(
                            f"{self._O_magma.name()} meet {missing_order.name()} eq {self._O_magma.name()}"
                        )
                        assert self.magma(
                            f"Discriminant({self._O_magma.name()}) eq {self.level*self.discriminant}*{ZZ_magma.name()}"
                        )
                    else:
                        self._O_magma = self._Omax_magma
                else:
                    self._O_magma = self.magma(
                        f"{info_magma._O_magma.name()} meet {intersection._O_magma.name()}"
                    )
                    assert self.magma(
                        f"{self._O_magma.name()} meet {intersection._O_magma.name()} eq {self._O_magma.name()}"
                    )
                    assert self.magma(
                        f"Discriminant({self._O_magma.name()}) eq {self.level*self.discriminant}*{ZZ_magma.name()}"
                    )
            else:
                self._O_magma = self.magma.Order([self._B_magma(o) for o in O_magma])
            if self._compute_presentation:
                self._D_magma = self.magma.UnitDisc(Precision=1000)
            else:
                try:
                    self._D_magma = info_magma._D_magma
                except AttributeError:
                    pass
        self._F_magma = self._B_magma.BaseRing()
        verbose("Spent %s seconds in init_magma_objects" % walltime(wtime))

    def _quaternion_to_list(self, x):
        return (
            self._get_basis_invmat() * matrix(QQ, 4, 1, x.coefficient_tuple())
        ).list()

    # rationalquaternion
    def compute_quadratic_embedding(self, D, **kwargs):
        r"""
        The image of `\sqrt{D}` under an optimal embedding of the maximal order of
        `\QQ(\sqrt{D})` into the order (computed with PARI or with Magma, as the group).

        A non-fundamental discriminant `D = d_K f^2` stands for the order of conductor `f`
        (see :func:`darmonpoints.util.discriminant_conductor`), which this does not embed;
        an optimal embedding of it has to be given to ``embed_order`` as
        ``quadratic_embedding``::

            sage: from darmonpoints.arithgroup import ArithGroup_rationalquaternion
            sage: ArithGroup_rationalquaternion.compute_quadratic_embedding(None, 588)
            Traceback (most recent call last):
            ...
            NotImplementedError: Only the maximal order of Q(sqrt(588)) is embedded, not the order of discriminant 588 (conductor 7); pass an optimal embedding of it as quadratic_embedding
        """
        f = discriminant_conductor(D)[1]
        if f != 1:
            raise NotImplementedError(
                "Only the maximal order of Q(sqrt(%s)) is embedded, not the order of discriminant %s"
                " (conductor %s); pass an optimal embedding of it as quadratic_embedding"
                % (D, D, f)
            )
        if self._is_pari_backend():
            # Image of sqrt(D) under an embedding of the maximal order of
            # QQ(sqrt(D)) into the order.
            K = QuadraticField(D, names="beta")
            w = K.maximal_order().ring_generators()[0]
            x = self._QA.element_with_minpoly(self._O_mat, w.trace(), w.norm())
            r0, r1 = w.coordinates_in_terms_of_powers()(K.gen())
            return r0 + r1 * x
        QQmagma = self.magma.Rationals()
        ZZmagma = self.magma.Integers()
        a, b = self.B.invariants()
        Btmp = self.magma.QuaternionAlgebra(QQmagma, a, b)

        def quat_to_mquat(x):
            v = list(x)
            return Btmp(v[0]) + sum(v[i + 1] * Btmp.gen(i + 1) for i in range(3))

        O_magma = self.magma.QuaternionOrder(
            ZZmagma, [quat_to_mquat(o) for o in self._get_O_basis()]
        )
        K_magma = self.magma.RadicalExtension(QQmagma, 2, D)
        OK_magma = K_magma.MaximalOrder()
        _, iota = self.magma.Embed(OK_magma, O_magma, nvals=2)
        mu_magma = iota.Image(OK_magma(K_magma.gen(1)))
        Bgens = list(self.B.gens())
        return magma_quaternion_to_sage(self.B, Btmp(mu_magma), self.magma)

    # rationalquaternion
    def embed_order(
        self, p, D, prec, outfile=None, return_all=False, extra_conductor=1, **kwargs
    ):
        r"""
        The fixed point ``tau`` and the generator ``gamma`` of the stabilizer, in the group,
        of an embedding of a quadratic order of `K = \QQ(\sqrt{D})`.

        The embedding ``phi`` is given by the image ``quadratic_embedding`` of `\sqrt{D}`
        (computed by ``compute_quadratic_embedding``, for the maximal order, if it is not
        given). The order embedded optimally by ``phi``, `\ZZ + c O_K`, is found from it:
        its conductor `c` is the smallest positive integer with `\phi(c w) \in R` (`w` the
        generator of `O_K`). It is 1 for an optimal embedding of `O_K`, and `f` for an
        optimal embedding of the order `O_D` of a non-fundamental discriminant
        `D = d_K f^2`. ``gamma`` is the image of the smallest power of the fundamental unit
        (squared if of norm -1) in the order of conductor ``c * extra_conductor``.

        EXAMPLES::

            sage: from darmonpoints.sarithgroup import BigArithGroup
            sage: GS = BigArithGroup(23, 6, 1, outfile='/dev/null')
            sage: gamma, tau = GS.Gn.embed_order(23, 5, 20, outfile='/dev/null')
            sage: gamma.quaternion_rep.reduced_norm()
            1

        A non-fundamental discriminant such as `20 = 5 \cdot 2^2` stands for the order of
        conductor 2 of `\QQ(\sqrt{5})`, whose optimal embeddings are not computed here (see
        ``compute_quadratic_embedding``)::

            sage: GS.Gn.embed_order(23, 20, 20, outfile='/dev/null')
            Traceback (most recent call last):
            ...
            NotImplementedError: Only the maximal order of Q(sqrt(20)) is embedded, not the order of discriminant 20 (conductor 2); pass an optimal embedding of it as quadratic_embedding

        An optimal embedding of the order of conductor 7 of `\QQ(\sqrt{3})`, of
        discriminant `588 = 12 \cdot 7^2`: the embedding of `\ZZ[\sqrt{3}]` conjugated by an
        element of norm 7 (as 7 is inert in `\QQ(\sqrt{3})`, `\sqrt{3}` is no longer sent
        into the order)::

            sage: G = BigArithGroup(5, 6, 1, use_shapiro=False, outfile='/dev/null')
            sage: GG = G.large_group()
            sage: s = GG.compute_quadratic_embedding(3)
            sage: x = next(a * 14 * s * a**-1 for a in GG.get_hecke_reps(7) if not GG._is_in_order(a * s * a**-1))
            sage: x**2, GG._is_in_order(x / 2), GG._is_in_order(x / 14)
            (588, True, False)
            sage: gamma, tau = GG.embed_order(5, 588, 20, quadratic_embedding=x, outfile='/dev/null')
            sage: g = gamma.quaternion_rep
            sage: g * x == x * g, g.reduced_norm(), g.reduced_trace()
            (True, 1, 194)

        This is the image of `(2 + \sqrt{3})^4 = 97 + 4 \sqrt{588}`, the smallest power of the
        fundamental unit in the order of conductor 7. For the optimal embedding of
        `\ZZ[\sqrt{3}]` it is `2 + \sqrt{3}` itself::

            sage: gamma, tau = GG.embed_order(5, 12, 20, quadratic_embedding=2 * s, outfile='/dev/null')
            sage: gamma.quaternion_rep.reduced_trace()
            4

        The same with a group computed by Magma::

            sage: # optional - magma
            sage: G = BigArithGroup(5, 6, 1, magma=Magma(), use_shapiro=False, outfile='/dev/null')
            sage: GG = G.large_group()
            sage: s = GG.compute_quadratic_embedding(3)
            sage: x = next(a * 14 * s * a**-1 for a in GG.get_hecke_reps(7) if not GG._is_in_order(a * s * a**-1))
            sage: x**2, GG._is_in_order(x / 2), GG._is_in_order(x / 14)
            (588, True, False)
            sage: gamma, tau = GG.embed_order(5, 588, 20, quadratic_embedding=x, outfile='/dev/null')
            sage: g = gamma.quaternion_rep
            sage: g * x == x * g, g.reduced_norm(), g.reduced_trace()
            (True, 1, 194)
        """
        mu = kwargs.get("quadratic_embedding", None)
        if mu is None:
            mu = self.compute_quadratic_embedding(D, **kwargs)
        # The optimal embedding is only determined up to its orientation:
        # orientation=-1 uses the conjugate embedding (sqrt(D) -> -mu), which
        # replaces the Darmon period J by J^-1 (up to torsion).
        if kwargs.get("orientation", 1) == -1:
            mu = -mu
        F = self.base_ring()
        t = PolynomialRing(F, names="t").gen()
        K = F.extension(t * t - D, names="beta")
        w = K.maximal_order().ring_generators()[0]
        verbose("w is %s" % w)
        verbose("w.minpoly() = %s" % w.minpoly())
        QQp = Qp(p, prec)
        w_minpoly = w.minpoly().change_ring(QQp)
        coords = w.coordinates_in_terms_of_powers()
        r0, r1 = coords(K.gen())
        Cp = kwargs.pop("padic_field", None)
        if Cp is None:
            Cp = QQp.extension(w_minpoly, names="g")
            v0 = K.hom([Cp(r0) + Cp(r1) * Cp.gen()])
        else:
            t = K.gen().trace()
            n = K.gen().norm()
            gp = (t + our_sqrt(Cp(t * t - 4 * n))) / 2
            v0 = K.hom([gp])
        try:
            phi = K.hom([mu])
        except (ValueError, TypeError):
            phi = K.hom([mu / 2])
        fwrite(
            "# d_K = %s, h_K = %s, h_K^- = %s"
            % (K.discriminant(), K.class_number(), len(K.narrow_class_group())),
            outfile,
        )
        fwrite("# w is %s" % w, outfile)
        fwrite("# w_K satisfies: %s" % w.minpoly(), outfile)
        fwrite("# Cp has precision: %s" % Cp.precision_cap(), outfile)
        # The conductor of the order embedded optimally by phi: phi(c * w) is in R for c
        # dividing the index of Z[sqrt(D)] in O_K (or twice it, if phi(sqrt(D)) is not in R)
        conductor = next(
            (c for c in ZZ(2 * r1).abs().divisors() if self._is_in_order(phi(c * w))),
            None,
        )
        if conductor is None:  # AssertionError, as the assert this replaces (callers catch it)
            raise AssertionError(
                "The quadratic embedding does not map an order of K = Q(sqrt(%s)) into the order"
                % D
            )
        if conductor != 1:
            fwrite(
                "# Optimal embedding of the order of conductor %s" % conductor, outfile
            )
        extra_conductor = conductor * ZZ(extra_conductor)

        iotap = self.get_embedding(prec)

        eps0 = K.units()[0]
        # Distinguish between negative and positive norm fundamental units.
        if eps0.norm() != 1:
            eps0 = eps0**2

        eps = eps0
        while coords(eps)[1] % extra_conductor != 0:
            eps *= eps0
        gamma = self(phi(eps))

        a, b, c, d = iotap(gamma.quaternion_rep).list()

        DD = our_sqrt(Cp((a + d) ** 2 - 4))
        tau1 = (Cp(a - d) + DD) / Cp(2 * c)
        tau2 = (Cp(a - d) - DD) / Cp(2 * c)

        m1 = Matrix(Cp, 2, 1, [tau1, 1])
        m2 = Matrix(Cp, 2, 1, [tau2, 1])

        if iotap(phi(K.gen())).change_ring(Cp) * m1 != v0(K.gen()) * m1:
            assert iotap(phi(K.gen())).change_ring(Cp) * m2 == v0(K.gen()) * m2
            tau1, tau2 = tau2, tau1

        fwrite("# O_K to R_0 given by w_K |-> %s" % phi(w), outfile)
        fwrite("# gamma_psi = %s" % gamma, outfile)
        fwrite("# tau_psi satisfies %s = 0" % (our_algdep(tau1, 8).factor()), outfile)
        fwrite("# tau_psi = %s" % (tau1), outfile)
        fwrite(
            "# (where {g} satisfies: {defpoly})".format(
                g=Cp._names[0], defpoly=Cp.defining_polynomial(exact=True)
            ),
            outfile,
        )
        if return_all:
            return gamma, tau1, tau2
        else:
            return gamma, tau1

    @cached_method(
        key=lambda self, N, use_magma, return_all, radius, max_elements, force_sign: (
            self,
            N,
            return_all,
            max_elements,
        )
    )
    def element_of_norm(
        self,
        N,
        use_magma=True,
        return_all=False,
        radius=-1,
        max_elements=-1,
        force_sign=None,
    ):  # in rationalquaternion
        N = ZZ(N)
        if force_sign is None:
            force_sign = "P" not in self._grouptype
        if use_magma and self._is_pari_backend():
            candidate = self._QA.element_of_norm(self._O_mat, N)
            if force_sign:
                candidate = self._fix_sign(candidate, N)
            return [candidate] if return_all else candidate
        if use_magma:
            # assert return_all == False
            elt_magma = self._O_magma.ElementOfNorm(N * self._F_magma.Integers())
            candidate = self.B(
                [
                    magma_F_elt_to_sage(self.F, elt_magma.Vector()[m + 1], self.magma)
                    for m in range(4)
                ]
            )

            if force_sign:
                candidate = self._fix_sign(candidate, N)
            # assert candidate.reduced_norm() == N
            if return_all:
                return [candidate]
            else:
                return candidate
        else:
            v = list(self._get_O_basis())
            verbose("Doing long enumeration...")
            M = 0
            if return_all:
                all_candidates = []
            while M != radius:
                M += 1
                verbose("M = %s,radius = %s" % (M, radius))
                verbose("v = %s" % list(v))
                for a0, an in product(
                    range(M), product(range(-M, M + 1), repeat=len(v) - 1)
                ):
                    candidate = sum(
                        (ZZ(ai) * vi for ai, vi in zip([a0] + list(an), v)), self.B(0)
                    )
                    if candidate.reduced_norm() == N:
                        if not return_all:
                            return candidate
                        else:
                            all_candidates.append(candidate)
                            if len(all_candidates) == max_elements:
                                verbose(
                                    "Found %s elements of requested norm"
                                    % len(all_candidates)
                                )
                                return all_candidates
            if return_all:
                verbose("Found %s elements of requested norm" % len(all_candidates))
                return all_candidates
            else:
                raise RuntimeError("Not found")

    @cached_method(key=lambda self, radius: self)
    def non_positive_unit(self, radius=-1):
        v = self._get_O_basis()
        verbose("Doing long enumeration...")
        M = 0
        while M != radius:
            M += 1
            verbose("M = %s,radius = %s" % (M, radius))
            for a0, an in product(
                range(M), product(range(-M + 1, M), repeat=len(v) - 1)
            ):
                candidate = self.B(sum(ai * vi for ai, vi in zip([a0] + list(an), v)))
                if candidate.reduced_norm() == -1:
                    return candidate


class ArithGroup_rationalmatrix(ArithGroup_matrix_generic):
    def __init__(
        self,
        level,
        info_magma=None,
        grouptype=None,
        magma=None,
        compute_presentation=True,
        **kwargs,
    ):
        from sage.modular.arithgroup.congroup_gammaH import GammaH_constructor

        if grouptype == "PGL2":
            verbose("Changing grouptype to PSL2!!")
            grouptype = "PSL2"
        elif grouptype == "GL2":
            verbose("Changing grouptype to SL2!!")
            grouptype = "SL2"
        assert grouptype in ["SL2", "PSL2"]
        self._grouptype = grouptype
        self._compute_presentation = compute_presentation
        self.magma = magma
        self.F = QQ
        self.discriminant = ZZ(1)
        try:
            self.level = ZZ(level)
            self._Gamma0_farey = GammaH_constructor(self.level, 0).farey_symbol()
        except TypeError:
            self.level = ZZ(level[0])
            self.nebentypus = level[1]
            self._Gamma0_farey = GammaH_constructor(self.level, level[1]).farey_symbol()
        self.F_units = []

        self._prec_inf = -1

        self.B = MatrixSpace(QQ, 2, 2)
        self.Ugens = []
        self._gens = []
        temp_relation_words = []
        I = SL2Z([1, 0, 0, 1])
        E = SL2Z([-1, 0, 0, -1])
        minus_one = None
        for i, g in enumerate(self._Gamma0_farey.generators()):
            newg = self.B([g.a(), g.b(), g.c(), g.d()])
            if newg == I:
                continue
            newg.set_immutable()
            self.Ugens.append(newg)
            self._gens.append(
                self.element_class(
                    self, quaternion_rep=newg, word_rep=[i + 1], check=False
                )
            )
            if g.matrix() ** 2 == I.matrix():
                temp_relation_words.append([(i, 2)])
                if minus_one is not None:
                    temp_relation_words.append([(i, -1)] + minus_one)
                minus_one = [(i, 1)]
            elif g.matrix() ** 2 == E.matrix():
                temp_relation_words.append([(i, 4)])
                if minus_one is not None:
                    temp_relation_words.append([(i, -2)] + minus_one)
                minus_one = [(i, 2)]
            elif g.matrix() ** 3 == I.matrix():
                temp_relation_words.append([(i, 3)])
            elif g.matrix() ** 3 == E.matrix():
                temp_relation_words.append([(i, 6)])
                if minus_one is not None:
                    temp_relation_words.append([(i, -3)] + minus_one)
                minus_one = [(i, 3)]
            else:
                assert g.matrix() ** 24 != I.matrix()
        self.F_unit_offset = len(self.Ugens)
        if minus_one is not None:
            self.minus_one_long = syllables_to_tietze(minus_one)
        self._relation_words = []
        for rel in temp_relation_words:
            sign = prod(
                (self._gens[g].quaternion_rep ** a for g, a in rel), z=self.B.one()
            )
            if sign == self.B.one() or "P" in self._grouptype:
                self._relation_words.append(syllables_to_tietze(rel))
            else:
                assert sign == self.B(-1)
                newrel = rel + tietze_to_syllables(self.minus_one_long)
                sign = prod(
                    (self._gens[g].quaternion_rep ** a for g, a in newrel),
                    z=self.B.one(),
                )
                assert sign == self.B.one()
                self._relation_words.append(syllables_to_tietze(newrel))
        super().__init__(**kwargs)
        ArithGroup_generic.__init__(self, **kwargs)

    def _repr_(self):
        return "Matrix Arithmetic Group of level = %s" % (self.level)
        a, b, c, d = x.list()
        return [a, b, QQ(c) / self.level, d]

    def _quaternion_to_list(self, x):
        return x.list()

    @cached_method
    def fundamental_domain(self):
        rho = (-1 + AA(-3).sqrt()) / 2
        return [10**6 * AA(-1).sqrt(), rho, rho + 1]

    def get_archimedean_embedding(self, prec=None):  # matrix
        r"""
        Returns an embedding of the quaternion algebra
        into the algebra of 2x2 matrices with coefficients in `\QQ_p`.

        INPUT:

        - prec -- Integer. The precision of the splitting.

        """
        return lambda x: x

    @cached_method
    def fundamental_domain_data(self):
        r"""
        Returns a list of triples (v_i, v_{i+1}, g_i),
        where the v_i are vertices of a fundamental domain D,
        and the g_i are matrices, such that
        (g_i * D) cap D = (v_i, v_{i+1}).
        """
        ans = []
        rho = (-1 + AA(-3).sqrt()) / 2
        S = self(matrix(ZZ, 2, 2, [0, -1, 1, 0]))
        T = self(matrix(ZZ, 2, 2, [1, 1, 0, 1]))
        ans.append((Infinity, rho, T**-1))
        ans.append((rho, rho + 1, S))
        ans.append((rho + 1, Infinity, T))
        return ans

    def is_in_fundom(self, t, v0=None):
        if v0 is None:
            v0 = lambda x: x
        if is_infinity(t):
            return True
        else:
            return 2 * t.real_part().abs() <= 1 and t.norm() >= 1

    def find_fundom_rep(self, tau, v0=None):  # rational matrix
        r"""
        Returns t0 and g such that g*t0 = tau, and t0 is in the fundamental domain
        """
        if v0 is None:
            v0 = lambda x: x
        g = Matrix(ZZ, 2, 2, [1, 0, 0, 1])
        if hasattr(tau, "norm"):
            nrm = lambda x: x.norm()
        else:
            nrm = lambda x: x**2
        while not self.is_in_fundom(tau, v0):
            t = tau.real_part().floor()
            tau -= t
            if tau.real_part() > 0.5:
                tau -= 1
                g = g * Matrix(ZZ, 2, 2, [1, t + 1, 0, 1])
            else:
                g = g * Matrix(ZZ, 2, 2, [1, t, 0, 1])
            if nrm(tau) < 1:
                tau = -1 / tau
                g = g * Matrix(ZZ, 2, 2, [0, -1, 1, 0])
        return tau, g

    def mat_list(
        self, x1, x2, v0=None, check_fundom=True, debug=False
    ):  # rationalmatrix
        r"""
        Returns a list S of matrices such that the geodesic (x1, x2) is contained in the union
        of the translates s*D (with s in S) of the standard fundamental domain D.
        """
        CC = x1.parent()
        x1 += CC.random_element(0.1) * x1.imag() ** 2
        x2 += CC.random_element(0.1) * x2.imag() ** 2
        if debug:
            from sage.repl.rich_output.pretty_print import show

            self._debug_plot = hyperbolic_polygon(
                [
                    CC(-0.5, 10**2),
                    self.fundamental_domain()[1],
                    self.fundamental_domain()[2],
                    CC(0.5, 10**2),
                ]
            )
        if v0 is None:
            v0 = lambda x: x

        # We first deal with the case of x1 or x2 being Infinity
        if is_infinity(x1) or is_infinity(x2):
            raise NotImplementedError

        verbose("Calling mat_list with x1 = %s and x2 = %s" % (x1, x2))

        if debug:
            show(self._debug_plot + hyperbolic_arc(x1, x2))
        x1_orig = x1
        x2_orig = x2
        n = 0
        g = 1
        if check_fundom and not self.is_in_fundom(x1):
            t0, g = self.find_fundom_rep(x1)
            x1, x2 = t0, self(g**-1) * x2
            if debug:
                show(self._debug_plot + hyperbolic_arc(x1, x2))
            verbose("x1 = %s, x2 = %s (move to fundom)" % (x1, x2))

        # Here we can assume that x1 is in the fundamental domain
        ans = [self(g)]
        while not self.is_in_fundom(x2):
            found = False
            candidate_list = []
            for v1, v2, g in self.fundamental_domain_data():
                z = intersect_geodesic_arcs(v1, v2, x1, x2)
                if z is not None:
                    candidate_list.append((z, g))
            verbose("len(candidate_list) = %s" % len(candidate_list))
            assert len(candidate_list) > 0, ":-("
            found = False
            for z, g in candidate_list:
                # We take a perturbation of z to avoid boundary problems
                eps = 10**-3
                z1, z2 = perturb_point_on_arc(x1, x2, z, eps)
                if not self.is_in_fundom(z1):
                    z1, z2 = z2, z1
                if not self.is_in_fundom(z1) or self.is_in_fundom(z2):
                    # z is close to a vertex (both perturbed points on the same
                    # side of the boundary): handled below if no other
                    # candidate works
                    continue
                t0 = g**-1 * z2
                verbose("t0 = %s" % t0)
                if debug:
                    show(
                        self._debug_plot
                        + hyperbolic_arc(z1, z2)
                        + point2d(t0, color="red")
                    )
                if self.is_in_fundom(t0):
                    x1 = t0
                    x2 = g**-1 * x2
                    if debug:
                        show(self._debug_plot + hyperbolic_arc(x1, x2))
                    verbose("x1 = %s, x2 = %s" % (x1, x2))
                    ans.append(ans[-1] * g)
                    found = True
                    break
            if not found:
                # The geodesic leaves the domain so close to a vertex that the
                # point just past the exit lies beyond the neighbouring tile g*D
                # (seen when the geodesic passes through an elliptic point).
                # Take that point (on the side of x2 of the exit, the candidate
                # farthest from x1), reduce it to the domain exactly,
                # h*t0 = z2, and keep both tiles g*D and h*D.
                z, g = max(candidate_list, key=lambda o: (o[0] - x1).abs())
                z1, z2 = perturb_point_on_arc(x1, x2, z, 10**-3)
                if (z1 - x2).abs() < (z2 - x2).abs():
                    z1, z2 = z2, z1
                t0, h = self.find_fundom_rep(z2)
                h = self(h)
                x1, x2 = t0, h**-1 * x2
                verbose("x1 = %s, x2 = %s (past a vertex)" % (x1, x2))
                prev = ans[-1]
                ans.append(prev * g)
                ans.append(prev * h)
        return ans

    def generate_wp_candidates(self, p, ideal_p, **kwargs):  # rationalmatrix
        initial_wp = kwargs.get("initial_wp")
        if self.level == 1:
            try:
                ans = matrix(QQ, 2, 2, [0, -1, ideal_p.gens_reduced()[0], 0])
            except AttributeError:
                ans = matrix(QQ, 2, 2, [0, -1, ideal_p, 0])
            yield ans
        else:
            # Follow Atkin--Li
            if initial_wp is None:
                p = ideal_p
                m = self.level
                g, w, z = ZZ(p).xgcd(-m)
                ans = matrix(QQ, 2, 2, [p, 1, p * m * z, p * w])
                all_initial = []
                for t in sorted(range(-8, 7)):
                    g, tinv, k = ZZ(t).xgcd(-p * m)
                    if g == 1:
                        new_initial = ans * matrix(QQ, 2, 2, [t, k, p * m, tinv])
                        all_initial.append(new_initial)
            else:
                all_initial = [initial_wp]
            for v1, v2 in cantor_diagonal(
                self.enumerate_elements(random=True),
                self.enumerate_elements(random=True),
            ):
                for tmp in all_initial:
                    yield v1 * tmp * v2

    # rationalmatrix
    def embed_order(
        self,
        p,
        D,
        prec,
        orientation=None,
        use_magma=True,
        outfile=None,
        return_all=False,
        extra_conductor=1,
        **kwargs,
    ):
        from .limits import (
            _find_initial_embedding_list,
            find_optimal_embeddings,
            order_and_unit,
        )

        M = self.level
        extra_conductor = ZZ(extra_conductor)
        F = self.base_ring()
        t = PolynomialRing(F, names="t").gen()
        K = F.extension(t * t - D, names="beta")
        r = K.gen()
        w = K.maximal_order().ring_generators()[0]
        r0, r1 = w.coordinates_in_terms_of_powers()(K.gen())
        QQp = Qp(p, prec)
        Cp = QQp.extension(w.minpoly(), names="g")
        v0 = K.hom([r0 + r1 * Cp.gen()])
        W = find_optimal_embeddings(
            K, use_magma=use_magma, extra_conductor=extra_conductor, magma=self.magma
        )[0]
        OD, u = order_and_unit(K, extra_conductor)
        wD = OD.ring_generators()[0]
        wDvec = w.coordinates_in_terms_of_powers()(wD)
        WD = wDvec[0] + wDvec[1] * W
        tau, gamma = _find_initial_embedding_list(v0, M, WD, orientation, OD, u)[0]
        gamma.set_immutable()

        padic_field = kwargs.pop("padic_field", None)
        if padic_field is not None:
            Cp = padic_field

        a, b, c, d = gamma.list()
        DD = our_sqrt(Cp((a + d) ** 2 - 4))
        tau1 = (Cp(a - d) + DD) / Cp(2 * c)
        tau2 = (Cp(a - d) - DD) / Cp(2 * c)

        padic_field = kwargs.pop("padic_field", None)
        if padic_field is not None:
            Cp = padic_field

        DD = our_sqrt(Cp((a + d) ** 2 - 4))
        tau1 = (Cp(a - d) + DD) / Cp(2 * c)
        tau2 = (Cp(a - d) - DD) / Cp(2 * c)

        fwrite("# gamma_psi = %s" % gamma, outfile)
        fwrite("# tau_psi satisfies %s = 0" % (our_algdep(tau1, 8).factor()), outfile)
        fwrite("# tau_psi = %s" % tau1, outfile)
        fwrite(
            "# (where {g} satisfies: {defpoly})".format(
                g=Cp._names[0], defpoly=Cp.defining_polynomial(exact=True)
            ),
            outfile,
        )
        if return_all:
            return self(gamma), tau1, tau2
        else:
            return self(gamma), tau1

    def embed_order_legacy(self, p, D, prec, outfile=None, return_all=False):
        r""" """
        from .limits import (
            _find_initial_embedding_list,
            find_optimal_embeddings,
            find_the_unit_of,
            order_and_unit,
        )

        F = self.base_ring()
        t = PolynomialRing(F, names="t").gen()
        K = F.extension(t * t - D, names="beta")
        verbose("Computing quadratic embedding to precision %s" % prec)
        mu = find_optimal_embeddings(
            K, use_magma=True, extra_conductor=1, magma=self.magma
        )[-1]
        verbose("Finding module generators")
        w = module_generators(K)[1]
        verbose("Done")
        w_minpoly = w.minpoly().change_ring(Qp(p, prec))
        Cp = Qp(p, prec).extension(w_minpoly, names="g")
        wl = w.list()
        assert len(wl) == 2
        r0 = -wl[0] / wl[1]
        r1 = 1 / wl[1]
        assert r0 + r1 * w == K.gen()
        padic_Kgen = Cp(r0) + Cp(r1) * Cp.gen()
        try:
            fwrite(
                "# d_K = %s, h_K = %s, h_K^- = %s"
                % (K.discriminant(), K.class_number(), len(K.narrow_class_group())),
                outfile,
            )
        except NotImplementedError:
            pass
        fwrite("# w_K satisfies: %s" % w.minpoly(), outfile)
        mu = r0 + r1 * mu
        assert K.gen(0).trace() == mu.trace() and K.gen(0).norm() == mu.determinant()
        iotap = self.get_embedding(prec)
        a, b, c, d = iotap(mu).list()
        X = PolynomialRing(Cp, names="X").gen()
        tau1 = (Cp(a - d) + 2 * padic_Kgen) / Cp(2 * c)
        tau2 = (Cp(a - d) - 2 * padic_Kgen) / Cp(2 * c)
        assert (Cp(c) * tau1**2 + Cp(d - a) * tau1 - Cp(b)) == 0
        assert (Cp(c) * tau2**2 + Cp(d - a) * tau2 - Cp(b)) == 0
        u = find_the_unit_of(self.F, K)
        gammalst = u.list()
        assert len(gammalst) == 2
        gammaquatrep = self.B(gammalst[0]) + self.B(gammalst[1]) * mu
        verbose(
            "gammaquatrep trd = %s and nrd = %s"
            % (gammaquatrep.trace(), gammaquatrep.determinant())
        )
        verbose("u trace = %s and unorm = %s" % (u.trace(), u.norm()))
        assert (
            gammaquatrep.trace() == u.trace() and gammaquatrep.determinant() == u.norm()
        )
        gammaq = gammaquatrep
        while True:
            try:
                gamma = self(gammaq)
                break
            except ValueError:
                gammaq *= gammaquatrep
        a, b, c, d = iotap(gamma.quaternion_rep).list()
        assert (c * tau1**2 + (d - a) * tau1 - b) == 0
        fwrite("# O_K to R_0 given by w_K |-> %s" % mu, outfile)
        fwrite("# gamma_psi = %s" % gamma, outfile)
        fwrite("# tau_psi satisfies %s = 0" % (our_algdep(tau1, 8).factor()), outfile)
        fwrite("# tau_psi = %s" % (tau1), outfile)
        fwrite("# (where g satisfies: %s)" % w.minpoly(), outfile)
        if return_all:
            return gamma, tau1, tau2
        else:
            return gamma, tau1

    def get_word_rep(self, delta):  # rationalmatrix
        level = self.level
        try:
            ans = list(
                self._Gamma0_farey.word_problem(SL2Z(delta.list()), output="standard")
            )
        except (RuntimeError, AssertionError):
            try:
                ans = list(
                    self._Gamma0_farey.word_problem(
                        SL2Z((-delta).list()), output="standard"
                    )
                )
            except (RuntimeError, AssertionError) as e:
                print("Delta = %s" % delta)
                print("Message: %s", str(e))
                assert 0
        tmp = multiply_out(ans, self.Ugens, self.B.one())
        delta = SL2Z(delta.list())
        err = delta * tmp**-1
        I = SL2Z([1, 0, 0, 1])
        E = SL2Z([-1, 0, 0, -1])
        gens = self._Gamma0_farey.generators()
        if err == I:
            return self.check_word(delta.matrix(), ans)
        else:
            assert err == E
            ans = self.minus_one_long + ans
            return self.check_word(delta.matrix(), ans)

    @cached_method(
        key=lambda self, N, use_magma, return_all, radius, max_elements, force_sign: (
            self,
            N,
            return_all,
        )
    )
    def element_of_norm(
        self,
        N,
        use_magma=False,
        return_all=False,
        radius=None,
        max_elements=None,
        force_sign=None,
    ):  # in rationalmatrix
        candidate = self.B([N, 0, 0, 1])
        set_immutable(candidate)
        if return_all:
            return [candidate]
        else:
            return candidate

    def non_positive_unit(self):
        return self.B([-1, 0, 0, 1])

    def _is_in_order(self, x):
        entries = x.list()
        if all([o.denominator() == 1 for o in entries]):
            if entries[2] % self.level == 0:
                if hasattr(self, "nebentypus"):
                    return ZZ(entries[0]) % self.level in self.nebentypus
                else:
                    return True
            else:
                return False
        else:
            return False


class ArithGroup_nf_generic(ArithGroup_generic):
    def __init__(
        self,
        base,
        a,
        b,
        level,
        info_magma=None,
        grouptype="PSL2",
        magma=None,
        timeout=0,
        compute_presentation=True,
        **kwargs,
    ):
        verbose(
            "Calling ArithGroup_nf_generic with parameters: %s, %s, %s, %s"
            % (base, a, b, level)
        )
        self.magma = magma
        self._backend = _select_backend(magma, kwargs.pop("backend", None))
        if base.signature()[1] == 0:
            self.algorithm = "jv"
        elif base.signature()[1] == 1:
            self.algorithm = "aurel"
        else:
            raise NotImplementedError("At most one complex place!")
        assert grouptype in ["SL2", "PSL2", "GL2", "PGL2"]
        self._prec_inf = -1

        self._grouptype = grouptype
        self._compute_presentation = compute_presentation
        self._elements_of_prime_norm = []
        if info_magma is not None:
            assert base is info_magma.F
            assert (a, b) == info_magma.B.invariants()
            self.a, self.b = base(a), base(b)
            self.abtuple = (self.a, self.b)
            self.F = info_magma.F
            self.B = info_magma.B
        else:
            self.F = base
            self.a, self.b = base(a), base(b)
            self.abtuple = (self.a, self.b)
            self.B = QuaternionAlgebra(self.F, self.a, self.b)
        self.level = base.ideal(level)
        if self._backend == "pari":
            self._init_pari_objects(
                info_magma,
                kwargs.pop("O_magma", None),
                kwargs.pop("intersection", None),
            )
        else:
            self._init_magma_objects(info_magma)
        if self._compute_presentation:
            self._init_geometric_data(**kwargs)
        else:
            self._init_kwargs = kwargs
        super().__init__(**kwargs)

    def _repr_(self):
        a, b = self.B.invariants()
        return f"Arithmetic Group attached to quaternion algebra with a = {a}, b = {b} and level = {self.level}"

    def _init_magma_objects(self, info_magma=None, intersection=None):  # NF generic
        r"""
        Initializes different Magma objects needed for calculations:

        - self._F_magma (base number field)
        - self._B_magma (quaternion algebra)
        - self._Omax_magma (maximal order in quaternion algebra)
        - self._O_magma
        - self._D_magma
        """
        wtime = walltime()
        verbose("Calling _init_magma_objects...")
        # Use order given by Pari/GP
        # w = self.F.maximal_order().ring_generators()[0]
        # wcoords = w.coordinates_in_terms_of_powers()
        # path = dirname(abspath(getfile(currentframe())))
        # verbose("Path = %s" % path)
        # ans = gp.eval('default(sopath, "%s/Fdoms")' % path)
        # verbose(ans)
        # ans = gp.eval("\\r %s/Fdoms/fdom.gp" % path)
        # verbose(ans)
        # Fp = gp.nfinit(str(QQ["y"](w.minpoly())))
        # abtuple = (self.a, self.b)
        # if abtuple != (1,1):
        #     Ap = gp.alginit(Fp, [QQ["y"](wcoords(o)) for o in abtuple])
        #     self.Ap = Ap
        # else:
        #     self.Ap = None

        if info_magma is None:
            Qx_magma = self.magma.PolynomialRing(self.magma.Rationals())
            xm = Qx_magma.gen(1)
            f = self.F.gen().minpoly()
            fmagma = sum(
                [
                    self.magma(ZZ(c)) * xm**i
                    for c, i in zip(f.coefficients(), f.exponents())
                ]
            )
            if f.degree() == 1:
                FF_magma = self.magma.RationalsAsNumberField()
            else:
                FF_magma = self.magma.NumberField(fmagma, DoLinearExtension=True)
            self._F_magma = FF_magma
            OF_magma = FF_magma.Integers()
            am, bm = sage_F_elt_to_magma(self._F_magma, self.a), sage_F_elt_to_magma(
                self._F_magma, self.b
            )
            self._B_magma = self.magma.QuaternionAlgebra(FF_magma, am, bm)
            if False:  # isinstance(self, ArithGroup_matrix_generic):
                i, j = self._B_magma.gen(1), self._B_magma.gen(2)
                k = i * j
                on = self._B_magma.One()
                self._Omax_magma = self.magma.Order(
                    [(on + i) / 2, (j + k) / 2, (j - k) / 2, (on - i) / 2]
                )
            else:
                # Omaxbasis = pari_ordmax_basis_to_sage(w, Ap)
                # Omaxbasis = [
                #     quaternion_to_magma_quaternion(self._B_magma, self.B(o))
                #     for o in Omaxbasis
                # ]
                # self._Omax_magma = self.magma.Order(Omaxbasis)
                self._Omax_magma = self._B_magma.MaximalOrder()
            if self.level != self.F.ideal(1):
                if False:  # isinstance(self, ArithGroup_matrix_generic):
                    i, j = self._B_magma.gen(1), self._B_magma.gen(2)
                    k = i * j
                    Pgen = sage_F_elt_to_magma(
                        self._F_magma, self.level.gens_reduced()[0]
                    )
                    on = self._B_magma.One()
                    self._O_magma = self.magma.Order(
                        [(on + i) / 2, (j + k) / 2, Pgen * (j - k) / 2, (on - i) / 2]
                    )
                else:
                    self._O_magma = self._Omax_magma.Order(
                        sage_F_ideal_to_magma(self._F_magma, self.level)
                    )
            else:
                self._O_magma = self._Omax_magma
            self._D_magma = self.magma.UnitDisc(Precision=1000)
        else:
            self._F_magma = info_magma._F_magma
            OF_magma = info_magma._F_magma.Integers()
            self._B_magma = info_magma._B_magma
            self._Omax_magma = info_magma._Omax_magma
            if self.level != self.F.ideal(1):
                if False:  # isinstance(self, ArithGroup_matrix_generic):
                    i, j = self._B_magma.gen(1), self._B_magma.gen(2)
                    k = i * j
                    Pgen = sage_F_elt_to_magma(
                        self._F_magma, self.level.gens_reduced()[0]
                    )
                    on = self._B_magma.One()
                    self._O_magma = self.magma.Order(
                        [(on + i) / 2, (j + k) / 2, Pgen * (j - k) / 2, (on - i) / 2]
                    )
                else:
                    if intersection is None:
                        # We compute the missing level and the intersection order
                        missing_level = sage_F_ideal_to_magma(
                            self._F_magma, self.level / info_magma.level
                        )
                        missing_order = info_magma._Omax_magma.Order(missing_level)

                        self._O_magma = self.magma(
                            f"{info_magma._O_magma.name()} meet {missing_order.name()}"
                        )
                    else:
                        self._O_magma = self.magma(
                            f"{info_magma._O_magma.name()} meet {intersection._O_magma.name()}"
                        )
                        assert self.magma(
                            f"{self._O_magma.name()} meet {intersection._O_magma.name()} eq {self._O_magma.name()}"
                        )
                        assert self.magma(
                            f"{sage_F_ideal_to_magma(self._F_magma, self.level)} eq Discriminant({self._O_magma.name()})"
                        )
            else:
                self._O_magma = self._Omax_magma
            try:
                self._D_magma = info_magma._D_magma
            except AttributeError:
                self._D_magma = self.magma.UnitDisc(Precision=1000)
        if not hasattr(self, "_F_magma"):
            self._F_magma = self._B_magma.BaseRing()

        # Create pari order
        verbose("Spent %s seconds in init_magma_objects" % walltime(wtime))

    def _matrix_embedding(self, t, n):
        r"""
        For `B = M_2(F)` (``self.B`` with invariants `(1, 1)`), an element of
        the order of level `N` (upper triangular modulo `N`) with reduced
        trace ``t`` and norm ``n``: the matrix
        `\begin{pmatrix} s & (s(t-s)-n)/g \\ g & t-s \end{pmatrix}` where `g`
        generates `N` and `s` is a root of `x^2 - t x + n` modulo `N` (which
        exists under the Heegner condition).
        """
        F = self.F
        N = self.F.ideal(self.level)
        g = N.gens_reduced()[0]
        if len(N.gens_reduced()) > 1:
            raise NotImplementedError("The level must be principal")
        s0 = None
        for res in N.residues():
            res = F(res)
            if res * res - t * res + n in N:
                s0 = res
                break
        if s0 is None:
            raise ValueError(
                "The quadratic order does not embed in the Eichler order (Heegner condition)"
            )
        A, Bm, Cm, D = s0, (s0 * (t - s0) - n) / g, g, t - s0
        # Matrix units of B = (1, 1) as in _get_O_basis: e11 = (1+i)/2,
        # e12 = (j+k)/2, e21 = (j-k)/2, e22 = (1-i)/2
        x = self.B([(A + D) / 2, (A - D) / 2, (Bm + Cm) / 2, (Bm - Cm) / 2])
        if not self._is_in_order(x):
            raise RuntimeError(
                "Could not embed the quadratic order in the matrix order"
            )
        return x

    def _quaternion_to_list(self, x):
        xlist = [u for o in x.coefficient_tuple() for u in o.list()]
        V = (
            self._get_basis_invmat() * matrix(QQ, 4 * self.F.degree(), 1, xlist)
        ).list()
        return [self.F(y) for y in zip(*[iter(V)] * self.F.degree())]

    def _is_in_order(self, x):
        # x is in the order iff its coordinates in the Z-basis of the order
        # are integers. (Grouping these coordinates into elements of F and
        # testing their integrality, as was done before, is wrong when the
        # Z-basis is not of the form r^i * o_k, e.g. for PARI's or Magma's
        # Z-bases, or when O_F != Z[r].)
        xlist = [u for o in x.coefficient_tuple() for u in o.list()]
        return (self._get_basis_invmat() * vector(QQ, xlist)).denominator() == 1

    # nf_quaternion
    def compute_quadratic_embedding(self, D, return_generator=False, **kwargs):
        if getattr(self, "_backend", "magma") == "pari":
            # Embed the maximal order of F(sqrt(D)) into the maximal order
            F = self.base_ring()
            t = PolynomialRing(F, names="t").gen()
            K = F.extension(t * t - D, names="beta")
            w = module_generators(K)[1]
            wl = K(w).list()
            if self._QA is None:
                x = self._matrix_embedding(w.trace(F), w.norm(F))
            else:
                x = self._QA.element_with_minpoly(
                    self._QA.maximal_order_matrix(), w.trace(F), w.norm(F)
                )
            # K.gen() = (w - wl[0]) / wl[1]
            ans = (x - wl[0]) / wl[1]
            assert ans.reduced_norm() == K.gen().norm(F)
            assert ans.reduced_trace() == K.gen().trace(F)
            if return_generator:
                return ans, w
            return ans
        O_magma = self._Omax_magma
        F_magma = self._F_magma

        F = self.base_ring()
        t = PolynomialRing(F, names="t").gen()
        f = t * t - D
        K = F.extension(f, names="beta")

        Fxmagma = self.magma.PolynomialRing(F_magma)
        Fxmagma.assign_names("x")
        xm = Fxmagma.gen(1)
        fm = sum(
            [
                sage_F_elt_to_magma(self._F_magma, c) * xm**i
                for c, i in zip(f.coefficients(), f.exponents())
            ]
        )
        K_magma = self.magma.NumberField(fm)
        OK_magma = K_magma.MaximalOrder()
        verbose("Calling magma Embed function...")
        try:
            _, iota = self.magma.Embed(OK_magma, O_magma, nvals=2)
        except RuntimeError:
            print("An error occurred!")
            print("OK_magma = %s" % OK_magma)
            print("O_magma =" % O_magma)
            raise RuntimeError("Error while computing quadratic embedding")
        verbose("Calling magma Embed function done!")

        wm = K_magma(OK_magma.Basis()[2])
        w = K(
            magma_F_elt_to_sage(self.F, wm[1], self.magma)
            + magma_F_elt_to_sage(self.F, wm[2], self.magma) * K.gen()
        )
        ans = magma_integral_quaternion_to_sage(
            self.B, O_magma, F_magma, iota.Image(OK_magma(K_magma.gen(1))), self.magma
        )
        assert ans.reduced_norm() == K.gen().norm(
            self.F
        ) and ans.reduced_trace() == K.gen().trace(self.F)
        ans = self.B(ans)
        if return_generator:
            verbose("w = %s, minpoly = %s" % (w, w.minpoly()))
            assert w in K.maximal_order()
            return ans, w
        else:
            return ans

    # nf_quaternion
    def embed_order(
        self,
        p,
        D,
        prec,
        outfile=None,
        return_all=False,
        extra_conductor=1,
        F_to_Qp=None,
        **kwargs,
    ):
        r""" """
        verbose("Computing quadratic embedding to precision %s" % prec)
        F = self.base_ring()
        t = PolynomialRing(F, names="t").gen()
        K = F.extension(t * t - D, names="beta")
        mu = self.compute_quadratic_embedding(D, return_generator=False)
        # See ArithGroup_rationalquaternion.embed_order for the orientation
        if kwargs.get("orientation", 1) == -1:
            mu = -mu
        verbose("Finding module generators")
        w = module_generators(K)[1]
        verbose("Done")
        w_minpoly = PolynomialRing(Qp(p, prec), names="x")(
            [F_to_Qp(o) for o in w.minpoly().coefficients(sparse=False)]
        )
        verbose("w_minpoly = %s" % w_minpoly)
        wl = w.list()
        assert len(wl) == 2
        r0 = -wl[0] / wl[1]
        r1 = 1 / wl[1]
        assert r0 + r1 * w == K.gen()
        try:
            fwrite(
                "# d_K = %s, h_K = %s, h_K^- = %s"
                % (K.discriminant(), K.class_number(), len(K.narrow_class_group())),
                outfile,
            )
        except NotImplementedError:
            pass
        fwrite("# w_K satisfies: %s" % w.minpoly(), outfile)
        assert (
            K.gen(0).trace(K.base_ring()) == mu.reduced_trace()
            and K.gen(0).norm(K.base_ring()) == mu.reduced_norm()
        )

        # found = False
        coords = lambda x: K(x).list()  # K.gen().coordinates_in_terms_of_powers()
        # phi = K.hom([mu, self.B(self.F.gen())], check=False)
        u0 = find_the_unit_of(self.F, K)
        assert u0.is_integral() and (1 / u0).is_integral()
        u = u0
        # Deal with nontrivial conductor
        while not self.F.ideal(extra_conductor).divides(self.F.ideal(coords(u)[1])):
            u *= u0
        gammalst = coords(u)
        verbose("gammalst = %s (length = %s)" % (gammalst, len(gammalst)))
        assert len(gammalst) == 2
        gammaquatrep = self.B(gammalst[0]) + self.B(gammalst[1]) * mu  # phi(u)
        verbose(
            "gammaquatrep trd = %s and nrd = %s"
            % (gammaquatrep.reduced_trace(), gammaquatrep.reduced_norm())
        )
        assert gammaquatrep.reduced_trace() == u.trace(
            self.F
        ) and gammaquatrep.reduced_norm() == u.norm(self.F)

        gammaq = gammaquatrep
        while True:
            try:
                gamma = self(gammaq)
                break
            except ValueError:
                gammaq *= gammaquatrep

        iotap = self.get_embedding(prec)
        a, b, c, d = iotap(gamma.quaternion_rep).list()
        padic_field = kwargs.pop("padic_field", None)
        if padic_field is not None:
            Cp = padic_field
        else:
            Cp = Qp(p, prec).extension(w_minpoly, names="g")
        verbose("Cp is %s" % Cp)

        DD = our_sqrt(Cp((a + d) ** 2 - 4))
        tau1 = (Cp(a - d) + DD) / Cp(2 * c)
        tau2 = (Cp(a - d) - DD) / Cp(2 * c)

        wlist = coords(w)
        assert len(wlist) == 2
        wquatrep = self.B(wlist[0]) + self.B(wlist[1]) * mu  # phi(w)

        fwrite("# O_K to R_0 given by w_K |-> %s" % wquatrep, outfile)
        fwrite("# gamma_psi = %s" % gamma, outfile)
        fwrite("# tau_psi satisfies %s = 0" % (our_algdep(tau1, 8).factor()), outfile)
        fwrite("# tau_psi = %s" % tau1, outfile)
        fwrite(
            "# (where {g} satisfies: {defpoly})".format(
                g=Cp._names[0], defpoly=Cp.defining_polynomial(exact=True)
            ),
            outfile,
        )
        if return_all:
            return gamma, tau1, tau2
        else:
            return gamma, tau1

    def element_of_prime_norm(self, max_norm, radius=-1):
        v = self._get_O_basis()
        verbose("Doing long enumeration...")
        M = 0
        F = self.B.base_ring()
        while M != radius:
            M += 1
            verbose("M = %s,radius = %s" % (M, radius))
            for a0, an in product(
                range(M), product(range(-M + 1, M), repeat=len(v) - 1)
            ):
                candidate = self.B(sum(ai * vi for ai, vi in zip([a0] + list(an), v)))
                candidate_norm = F(candidate.reduced_norm())
                if candidate_norm == 0:
                    continue
                if (
                    F.ideal(candidate_norm).is_prime()
                    and candidate_norm.norm().abs() < max_norm
                ):
                    self._elements_of_prime_norm.append(candidate)
                    yield candidate

    @cached_method(
        key=lambda self, N, use_magma, return_all, radius, max_elements, force_sign: (
            self,
            N,
            return_all,
            max_elements,
        )
    )
    def element_of_norm(
        self,
        N,
        use_magma=True,
        return_all=False,
        radius=-1,
        max_elements=-1,
        force_sign=None,
    ):  # in nf_generic
        Nideal = self.F.ideal(N)
        try:
            N = N.gens_reduced()[0]
        except AttributeError:
            pass
        if force_sign is None:
            force_sign = "P" not in self._grouptype
        if return_all and radius < 0 and max_elements < 0:
            raise ValueError("Radius must be positive")

        x = QQ["x"].gen()
        B = self.B
        F = self.B.base_ring()
        try:
            K1 = F.extension(x * x - B.invariants()[0], names="y1")
            phi1 = lambda z: list(z)[0] + list(z)[1] * B.gen(0)
            NK1f = K1.ideal(Nideal.gens_reduced()[0]).factor()
        except ValueError:
            NK1f = []
        try:
            K2 = F.extension(x * x - B.invariants()[1], names="y2")
            phi2 = lambda z: list(z)[0] + list(z)[1] * B.gen(1)
            NK2f = K2.ideal(Nideal.gens_reduced()[0]).factor()
        except ValueError:
            NK2f = []
        found_candidate = False
        if len(NK1f) == 2:
            gr = NK1f[0][0].gens_reduced()
            if len(gr) == 1:
                candidate = phi1(gr[0])
                if self._is_in_order(candidate):
                    found_candidate = True
        if not found_candidate and len(NK2f) == 2:
            gr = NK2f[0][0].gens_reduced()
            if len(gr) == 1:
                candidate = phi2(gr[0])
                if self._is_in_order(candidate):
                    found_candidate = True
        if not found_candidate and getattr(self, "_backend", "magma") == "pari":
            candidate = self._QA.element_of_norm(self._O_mat, N)
        elif not found_candidate:
            elt_magma = self._O_magma.ElementOfNorm(
                sage_F_ideal_to_magma(self._F_magma, Nideal)
            )
            candidate = magma_quaternion_to_sage(self.B, elt_magma, self.magma)
        if force_sign:
            candidate = self._fix_sign(candidate, N)
        if return_all:
            return [candidate]
        else:
            return candidate

    @cached_method(key=lambda self, radius: self)
    def non_positive_unit(self, radius=-1):
        if self._is_pari_backend() and hasattr(self, "_unit_negative_at_split_place"):
            # Fuchsian groups: an element whose norm is a unit, negative at the
            # split real place (found by PARI rather than by enumeration)
            try:
                return self._unit_negative_at_split_place()
            except RuntimeError:
                pass
        v = self._get_O_basis()
        verbose("Doing long enumeration...")
        M = 0
        ideal_one = self.F.ideal(1)
        while M != radius:
            M += 1
            verbose("M = %s,radius = %s" % (M, radius))
            for a0, an in product(
                range(M), product(range(-M + 1, M), repeat=len(v) - 1)
            ):
                candidate = self.B(sum(ai * vi for ai, vi in zip([a0] + list(an), v)))
                if (
                    self.F.ideal(candidate.reduced_norm()) == ideal_one
                    and candidate.reduced_norm() != 1
                ):
                    return candidate


class ArithGroup_nf_fuchsian(ArithGroup_nf_generic, ArithGroup_fuchsian_generic):
    def _init_geometric_data(self, timeout=0, **kwargs):  # nf quaternion
        if timeout != 0:
            raise NotImplementedError("Timeout functionality not implemented yet")
        if self._is_pari_backend():
            return self._init_geometric_data_pari(**kwargs)
        filename = kwargs.get("filename", None)
        if filename is not None:
            raise NotImplementedError
        Gm = self.magma.FuchsianGroup(self._O_magma.name())
        self.Gm = Gm  # DEBUG
        FDom_magma = Gm.FundamentalDomain()  # self._D_magma.name()) # Debug
        self._fundamental_domain = [
            ComplexField(1000)(o.Real().sage(), o.Imaginary().sage())
            for o in FDom_magma
        ]
        Um, _, m2_magma = Gm.Group(nvals=3)
        self.Ugens = [
            magma_quaternion_to_sage(
                self.B, self._B_magma(m2_magma.Image(Um.gen(n + 1))), self.magma
            )
            for n in range(len(Um.gens()))
        ]

        Uside_magma = Gm.get_magma_attribute("ShimGroupSidepairs")
        mside_magma = Gm.get_magma_attribute("ShimGroupSidepairsMap")

        self.Uside = [
            magma_quaternion_to_sage(
                self.B, self._B_magma(m2_magma.Image(mside_magma.Image(g))), self.magma
            )
            for g in Uside_magma.Generators()
        ]

        # We initialize some attributes by calling this function stupidly
        self.magma.WordProblem(Gm(1))

        gquats_magma = Gm.get_magma_attribute("ShimGroupSidepairsQuats")
        self.ngquats = ZZ(len(gquats_magma[1]))
        emb = self.get_archimedean_embedding(1000)
        self.gquats = translate_into_twosided_list(
            [
                [
                    magma_quaternion_to_sage(
                        self.B,
                        self._B_magma(gquats_magma[i + 1][n + 1].Quaternion()),
                        self.magma,
                    )
                    for n in range(len(gquats_magma[i + 1]))
                ]
                for i in range(2)
            ]
        )
        self.embgquats = [None] + [emb(g) for g in self.gquats[1:]]

        self.pi = 4 * RealField(800)(1).arctan()
        self.findex = [
            ZZ(x._sage_()) for x in Gm.get_magma_attribute("ShimGroupSidepairsIndex")
        ]
        self.fdargs = [
            float(x._sage_()) for x in Gm.get_magma_attribute("ShimFDArgs")
        ]  # DEBUG - low precision

        self.minus_one_long = [len(self.Ugens) + 1]
        self.Ugens.append(self.B(-1))

        self._gens = [
            self.element_class(self, quaternion_rep=g, word_rep=[i + 1], check=False)
            for i, g in enumerate(self.Ugens)
        ]

        temp_relation_words = [
            Um.Relations()[n + 1].LHS().ElementToSequence()._sage_()
            for n in range(len(Um.Relations()))
        ] + [[len(self.Ugens), len(self.Ugens)]]

        self._relation_words = []
        for rel in temp_relation_words:
            sign = multiply_out(rel, self.Ugens)
            if sign == 1 or "P" in self._grouptype:
                self._relation_words.append(rel)
            else:
                newrel = rel + self.minus_one
                assert multiply_out(newrel, self.Ugens, self.B.one()) == 1
                self._relation_words.append(newrel)

        F1 = FreeGroup(names=["x%s" % (i + 1) for i in range(len(self.Uside))])
        G1 = F1.quotient(
            [
                F1(Um.Relations()[i + 1].LHS().ElementToSequence()._sage_())
                for i in range(len(Um.Relations()))
            ]
        )
        G2 = FreeGroup(
            names=["y%s" % (i + 1) for i in range(len(self._gens))]
        ).quotient(self._relation_words)
        self._G1 = G1
        self._G2 = G2

        self.translate = [None] + [
            self.magma_word_problem(Gm, g**-1) for g in self.gquats[1:]
        ]
        self.translate_inv = [None] + [
            [-o for o in reversed(trans)] for trans in self.translate[1:]
        ]


class ArithGroup_nf_kleinian(ArithGroup_nf_generic):
    def _init_geometric_data(self, prec=800, center=None, timeout=0, **kwargs):
        verbose("Computing normalized basis (center = %s)" % center)
        """
        Initialize the following attributes:
        self._fundom_data
        self._RR
        self._vC
        self._HH
        self._center = self._HH(center)
        self._Pmat, self._Pmatinv
        self._simplification_iso
        self.Ugens
        self.F_units
        self.F_unit_offset
        self._relation_words
        self._gens
        """
        self.F_units = self.F.unit_group()
        if self._is_pari_backend():
            return self._init_geometric_data_kleinian_pari(
                center=center, timeout=timeout, **kwargs
            )
        filename = kwargs.get("filename", None)
        if filename is not None:
            filename += "_kleinian_{fielddisc}_{quatalg}_{levelnorm}_{grouptype}_{code}.sobj".format(
                fielddisc=-self.F.discriminant(),
                quatalg=self.B.discriminant().norm(),
                code=ZZ(hash(self.level)).abs(),
                levelnorm=self.level.norm(),
                grouptype=self._grouptype,
            )
            try:
                from sage.misc.persist import load

                geom_dict = load(filename)
                for ky, val in geom_dict.items():
                    setattr(self, ky, val)
                self._gens = [
                    self.element_class(
                        self, quaternion_rep=g, word_rep=[i + 1], check=False
                    )
                    for i, g in enumerate(self.Ugens)
                ]
                verbose("Initialized fundamental domain data from file %s" % filename)
                print("Initialized fundamental domain data from file %s" % filename)
                return
            except OSError:
                print("Will save fundamental domain data to file %s" % filename)
                verbose("Will save fundamental domain data to file %s" % filename)
                pass
        if "GL" in self._grouptype:
            # raise NotImplementedError('This implementation has bugs')
            grouptype = '"Units"'
        else:
            grouptype = '"NormOne"'
            assert "SL" in self._grouptype
        H = self.magma.QuaternionAlgebra(RealField(prec), -1, -1)
        if center is None:
            center = [QQ(1) / 3, QQ(-1) / 2, QQ(17) / 5, 0]
            magma_center = H(center)
        else:
            magma_center = H(center)
        periodenum = kwargs.get("periodenum", 100)
        enummethod = kwargs.get("enummethod", '"SmallBalls"')
        verbose("Seed = %s" % self.magma.eval("GetSeed()"))
        verbose(" O = %s" % self._O_magma)
        verbose(" Basis = %s" % self._O_magma.Basis())
        verbose(" ZBasis = %s" % self._O_magma.ZBasis())
        verbose(
            f"grouptype = {grouptype}, prec = {prec}, periodenum = {periodenum}, timeout = {timeout}"
        )

        verbose(f"magma_center = {magma_center}")

        # magma_level = sage_F_ideal_to_magma(self._F_magma, self.level)
        # verbose(f'magma_level = {magma_level}')
        _, f, e = self._O_magma.NormalizedBasis(
            GroupType=grouptype,
            nvals=3,
            pr=prec,
            pr_zetas=200,
            PeriodEnum=periodenum,
            Center=magma_center,
            max_time=timeout,
        )
        verbose("Done normalizedbasis")
        if f == self.magma(False):
            raise RuntimeError("Timed out (%s sec) in NormalizedBasis" % timeout)
        matlist = self.magma.GetMatrixList(f)

        verbose("Getting precision from Magma")
        try:
            self._RR = RR = RealField(
                (
                    len(str(f[1].Radius))
                    * RealField(20)(10).log()
                    / RealField(20)(2).log()
                ).ceil()
                - 13
            )
        except:
            self._RR = RR = RealField(800)
        verbose("Getting precision done")
        prec = RR.precision()
        CC = ComplexField(prec)
        all_complex_embs = [
            o for o in self.F.embeddings(CC) if o(self.F.gen()).imag() != 0
        ]
        assert len(all_complex_embs) == 2
        vC = all_complex_embs[0]
        tmp = self.magma.InfinitePlaces(self._F_magma)[1 + self.F.signature()[0]]
        if (
            vC(self.F.gen(0)).imag() * self._F_magma.gen(1).Evaluate(tmp).Im()._sage_()
        ) < 0:
            vC = all_complex_embs[1]
            assert (
                vC(self.F.gen(0)).imag()
                * self._F_magma.gen(1).Evaluate(tmp).Im()._sage_()
            ) > 0
        self._vC = vC
        self._HH = QuaternionAlgebra(RR, -1, -1)
        ih, jh, kh = self._HH.gens()
        self._center = self._HH(center)
        self._Pmat, self._Pmatinv = JtoP(self._HH, MatrixSpace(CC, 2, 2), self._center)
        i, j, k = self.B.gens()
        centerlist = sage_eval(
            self.magma.eval("[%s[i]`Center : i in [1..%s]]" % (f.name(), len(f))),
            {"i": ih, "j": jh},
        )
        radiuslist = sage_eval(
            self.magma.eval("[%s[i]`Radius : i in [1..%s]]" % (f.name(), len(f)))
        )
        matlist = sage_eval(
            self.magma.eval("[%s[i] : i in [1..%s]]" % (matlist.name(), len(f))),
            {"i": ih, "j": jh, "k": kh},
        )
        self._fundom_data = [
            (self._HH(c), RR(r), Matrix(self._HH, 2, 2, m))
            for c, r, m in zip(centerlist, radiuslist, matlist)
        ]

        verbose("Computing presentation")
        G, gens = f.Presentation(e, self._O_magma, nvals=2)
        Hm, GtoHm = self.magma.ReduceGenerators(G, nvals=2)
        r = self.F.gen()
        i, j, k = self.B.gens()
        chunk_length = 10
        ngens = len(gens)
        assert ngens == len(G.gens())
        nchunks = (QQ(ngens) / QQ(chunk_length)).ceil()
        verbose(
            "Done ReduceGenerators. Now calculating inverse iso for %s generators"
            % len(gens)
        )
        tmp_quaternions = []
        self._simplification_iso = []
        for tt in range(nchunks):
            verbose("... %s/%s ..." % (tt + 1, nchunks))
            i0 = tt * chunk_length + 1
            i1 = min((tt + 1) * chunk_length, ngens)
            newvec = sage_eval(
                self.magma.eval(
                    "[ElementToSequence(Image(%s,%s.i)) : i in [%s..%s]]"
                    % (GtoHm.name(), G.name(), i0, i1)
                )
            )
            self._simplification_iso.extend(list(newvec))
            tmp_quaternions.extend(
                sage_eval(
                    self.magma.eval(
                        "[%s[i] : i in [%s..%s]]" % (gens.name(), i0, i1)
                    ).replace("$.1", "r"),
                    {"r": r, "i": i, "j": j, "k": k},
                )
            )

        assert len(self._simplification_iso) == len(
            self._fundom_data
        ), "Simplification iso and facerels have different lengths (%s != %s)" % (
            len(self._simplification_iso),
            len(self._fundom_data),
        )
        verbose(
            "Done inverse isomorphism. Now calculating Ugens for %s generators"
            % len(Hm.gens())
        )
        self.Ugens = []
        wrds = sage_eval(
            self.magma.eval(
                "[ElementToSequence(%s!(%s.i)) : i in [1..%s]]"
                % (G.name(), Hm.name(), len(Hm.gens()))
            )
        )
        for wd in wrds:
            self.Ugens.append(multiply_out(wd, tmp_quaternions, self.B.one()))
        verbose("Done calculating Ugens. Now initializing relations")
        self.F_unit_offset = len(self.Ugens)
        if "P" not in self._grouptype:
            self.Ugens.extend([self.B(self.F(u)) for u in self.F_units.gens()])
            temp_relation_words = [
                Hm.Relations()[n + 1].LHS().ElementToSequence()._sage_()
                for n in range(len(Hm.Relations()))
            ] + [
                [self.F_unit_offset + i + 1] * ZZ(u.multiplicative_order())
                for i, u in enumerate(self.F_units.gens())
                if u.multiplicative_order() != Infinity
            ]
            self._relation_words = []
            for rel in temp_relation_words:
                remaining_unit = self.F_units(
                    self.F(multiply_out(rel, self.Ugens, self.B.one()))
                )
                assert remaining_unit.multiplicative_order() != Infinity
                ulist = remaining_unit.exponents()
                newrel = rel + syllables_to_tietze(
                    [(self.F_unit_offset + i, a) for i, a in enumerate(ulist) if a != 0]
                )
                assert multiply_out(newrel, self.Ugens, self.B.one()) == 1
                self._relation_words.append(newrel)
        else:
            self._relation_words = [
                Hm.Relations()[n + 1].LHS().ElementToSequence()._sage_()
                for n in range(len(Hm.Relations()))
            ]
        verbose("Done initializing relations. Now generators...")
        self._gens = [
            self.element_class(self, quaternion_rep=g, word_rep=[i + 1], check=False)
            for i, g in enumerate(self.Ugens)
        ]
        verbose("Done initializing generators")
        if filename is not None:
            ans = {}
            ans["_fundom_data"] = self._fundom_data
            ans["_RR"] = self._RR
            ans["_vC"] = self._vC
            ans["_HH"] = self._HH
            ans["_center"] = self._center
            ans["_Pmat"] = self._Pmat
            ans["_Pmatinv"] = self._Pmatinv
            ans["_simplification_iso"] = self._simplification_iso
            ans["F"] = self.F
            ans["B"] = self.B
            ans["Ugens"] = self.Ugens
            ans["F_unit_offset"] = self.F_unit_offset
            ans["_relation_words"] = self._relation_words
            from sage.misc.persist import save

            save(ans, filename)
            verbose("Saved to file")
        return

    def _fix_sign(self, x, N):
        # No sign conditions for fields with a complex place
        return x

    def _kleinian_order_data(self, center):
        r"""
        The order (and a maximal order containing it) in the format of
        :mod:`darmonpoints.kleinian`.
        """
        from .kleinian import KleinianOrderData

        B = self.B
        if self._QA is not None:
            QA = self._QA
            Mmax = QA.maximal_order_matrix()
            if self._O_mat.det().abs() == 1:
                maximal = None
            else:
                maximal = KleinianOrderData(
                    B,
                    QA.order_basis(Mmax),
                    lambda x: QA.is_in_order(Mmax, x),
                    center=center,
                )
        else:
            # B = M_2(F) with the standard maximal order
            i, j, k = B.gens()
            r = self.F.gen()
            basis_max = [
                r**e * o
                for o in [(1 + i) / 2, (j + k) / 2, (j - k) / 2, (1 - i) / 2]
                for e in range(self.F.degree())
            ]
            if self.level == self.F.ideal(1):
                maximal = None
            else:
                Mmat = matrix(
                    QQ,
                    [
                        [u for o in x.coefficient_tuple() for u in o.list()]
                        for x in basis_max
                    ],
                ).transpose()
                Mmatinv = Mmat.inverse()

                def in_max(x):
                    v = Mmatinv * vector(
                        QQ, [u for o in x.coefficient_tuple() for u in o.list()]
                    )
                    return all(c in ZZ for c in v)

                maximal = KleinianOrderData(B, basis_max, in_max, center=center)
        return KleinianOrderData(
            B, self._get_O_basis(), self._is_in_order, maximal=maximal, center=center
        )

    def _init_geometric_data_kleinian_pari(self, center=None, timeout=0, **kwargs):
        r"""
        Fundamental domain and presentation through the Python port of
        Aurel Page's algorithm (:mod:`darmonpoints.kleinian`).
        """
        from .kleinian import (
            KleinianTimeout,
            normalized_basis,
            presentation,
            simplify_presentation,
        )

        if center is None:
            center = [QQ(1) / 3, QQ(-1) / 2, QQ(17) / 5, 0]
        center = [QQ(c) for c in center]
        grouptype = "Units" if "GL" in self._grouptype else "NormOne"
        pr = kwargs.get("kleinian_prec", 60)
        data = self._kleinian_order_data(center[:3])
        try:
            res = normalized_basis(
                data,
                grouptype=grouptype,
                pr=pr,
                period_enum=kwargs.get("periodenum", 100),
                max_time=timeout,
            )
        except KleinianTimeout:
            raise RuntimeError("Timed out (%s sec) in NormalizedBasis" % timeout)
        faces = res["faces"]
        verbose("Done normalizedbasis (%s faces)" % len(faces))
        gens, rels = presentation(
            faces, res["finite_edges"], data, res["ctx"], res["embedding"]
        )
        verbose("Computing presentation")
        new_rels, images, preimages = simplify_presentation(len(gens), rels)
        self._simplification_iso = images

        bits = res["ctx"].bits
        self._RR = RR = RealField(bits)
        CC = ComplexField(bits)
        self._vC = data.complex_place(bits)
        self._HH = QuaternionAlgebra(RR, -1, -1)
        ih, jh, kh = self._HH.gens()
        self._center = self._HH(center)
        self._Pmat, self._Pmatinv = JtoP(self._HH, MatrixSpace(CC, 2, 2), self._center)

        def toHH(q):
            return self._HH([RR(o) for o in q])

        self._fundom_data = [
            (
                toHH(f.center),
                RR(f.radius),
                Matrix(self._HH, 2, 2, [toHH(o) for o in f.matrix]),
            )
            for f in faces
        ]
        self._kleinian_result = res
        self.Ugens = [multiply_out(w, gens, self.B.one()) for w in preimages]
        self.F_unit_offset = len(self.Ugens)
        if "P" not in self._grouptype:
            self.Ugens.extend([self.B(self.F(u)) for u in self.F_units.gens()])
            temp_relation_words = [list(r) for r in new_rels] + [
                [self.F_unit_offset + i + 1] * ZZ(u.multiplicative_order())
                for i, u in enumerate(self.F_units.gens())
                if u.multiplicative_order() != Infinity
            ]
            self._relation_words = []
            for rel in temp_relation_words:
                remaining_unit = self.F_units(
                    self.F(multiply_out(rel, self.Ugens, self.B.one()))
                )
                assert remaining_unit.multiplicative_order() != Infinity
                ulist = remaining_unit.exponents()
                newrel = rel + syllables_to_tietze(
                    [(self.F_unit_offset + i, a) for i, a in enumerate(ulist) if a != 0]
                )
                assert multiply_out(newrel, self.Ugens, self.B.one()) == 1
                self._relation_words.append(newrel)
        else:
            self._relation_words = [list(r) for r in new_rels]
        self._gens = [
            self.element_class(self, quaternion_rep=g, word_rep=[i + 1], check=False)
            for i, g in enumerate(self.Ugens)
        ]

    def _kleinianmatrix(self, gamma):
        B = gamma.parent()
        K = gamma.parent().base_ring()
        CC = ComplexField(self._RR.precision())
        vC = self._vC
        aa, bb = (vC(o) for o in B.invariants())
        sa = aa.sqrt()
        bsa = bb * sa
        P, Pinv = self._Pmat, self._Pmatinv
        x1, x2, x3, x4 = (vC(o) for o in gamma.coefficient_tuple())
        hi = self._HH.gen(0)
        hj = self._HH.gen(1)
        phi = lambda x: self._HH(x.real()) + hi * x.imag()
        m = (
            Pinv
            * Matrix(
                CC, 2, 2, [x1 + x2 * sa, x3 + x4 * sa, x3 * bb - x4 * bsa, x1 - x2 * sa]
            )
            * P
        )
        if gamma.reduced_norm() != 1:
            scal = 1 / m.determinant().sqrt()
            m *= scal
        a, b, c, d = m.apply_map(phi).list()
        A = (a + d.conjugate()) + (b - c.conjugate()) * hj
        B = (b + c.conjugate()) + (a - d.conjugate()) * hj
        C = (c + b.conjugate()) + (d - a.conjugate()) * hj
        D = (d + a.conjugate()) + (c - b.conjugate()) * hj
        return Matrix(self._HH, 2, 2, [A, B, C, D])

    @cached_method
    def fundamental_domain(self):
        raise NotImplementedError

    def get_word_rep(self, gamma):  # nf_kleinian
        HH = self._HH
        R = HH.base_ring()
        boundary = self._fundom_data
        eps = 2 ** -(R(HH.base_ring().precision()) / R(2))
        correct = False
        B = self.B
        deltaword = []
        gammainv = gamma**-1
        while not correct:
            z = HH(0)
            mat_gamma = self._kleinianmatrix(gammainv)
            gammaz = act_H3(mat_gamma, z)
            if len(boundary) == 0:
                raise RuntimeError("Empty boundary")
            lengthw = 0
            delta = B.one()
            while True:
                d = R(1)
                i0 = None
                for i, (center, radius, mat) in enumerate(boundary):
                    d1 = (
                        sum(o**2 for o in (gammaz - center).coefficient_tuple())
                        / radius**2
                    )
                    if d >= (1 + eps) * d1:
                        d = d1
                        i0 = i
                        break  # This might yield longer words, but should be faster!
                if i0 is None:
                    break
                gammaz = act_H3(boundary[i0][2], gammaz)
                deltaword.append(i0 + 1)
                lengthw += 1
            correct = -(sum(o**2 for o in gammaz.coefficient_tuple())).log(10) > 5.0
            if not correct:
                verbose("Error in word problem:")
                verbose("gamma = %s" % gamma)
                verbose("err = %s" % -(sum(o**2 for o in gammaz.coefficient_tuple())))
                raise RuntimeError("Error in word problem from Aurel 1")
        deltaword.reverse()
        try:
            c = sum((self._simplification_iso[o - 1] for o in deltaword), [])
        except IndexError:
            raise RuntimeError("Error in word problem from Aurel 2")
        return c


class ArithGroup_nf_matrix_new(ArithGroup_nf_generic, ArithGroup_matrix_generic):
    def __init__(
        self,
        base,
        level,
        level0=None,
        info_magma=None,
        grouptype="PSL2",
        magma=None,
        timeout=0,
        compute_presentation=None,
        **kwargs,
    ):
        assert level0 is None
        verbose("Initializing small group...")
        if level0 is None:
            level0 = base.ideal(1)
        self.G0 = ArithGroup_nf_matrix(
            base,
            base(1),
            base(1),
            level0,
            grouptype=grouptype,
            magma=magma,
            timeout=timeout,
            compute_presentation=True,
        )
        self._G0_gens_as_matrices = [
            self.G0.quaternion_to_matrix(g.quaternion_rep) for g in self.G0.gens()
        ]
        verbose("Done initializing small level group.")
        self.F = base
        self.B = self.G0.B
        self.magma = magma
        self._grouptype = grouptype
        self.level = base.ideal(level)
        """
        Compute generators of the subgroup Gamma_0(N), where N is the specified level.

        Write down representatives of the cosets
        for Gamma_0(N) in Gamma(1), which we identify with P^1(O_F/N). We already have
        code to compute with this: namely, cusp_reduction_table does precisely this.

        ALGORITHM :

        Retrieve the cusp reduction table. Recall that this is a dictionary with keys
        given by tuples (a,c) representing the element (a:c) in P^1(O_F/N). The entries
        are C, A, where c is the corresponding cusp (from cusp_set) and A is a matrix 
        taking C to a matrix with bottom row (a:c).
        Generate the coset representatives: this is given by taking A*C as we range 
        over all (A,C) in the values of cusp_reduction_table
        coset_reps is now a dictionary: keys are elements of P^1(O_F/N), and values are
        matrices which are coset reps for Gamma_0(N) in Gamma(1) cor. to these elements.
        """
        verbose("Computing coset reps...")
        self._coset_reps = {
            key: set_immutable(a * c)
            for key, (a, c) in self.cusp_reduction_table()[0].items()
        }
        verbose("Done computing coset reps.")
        ## compute the generators of H
        verbose("Computing the auxiliary data...")
        (
            self._gens_dict_auxiliary,
            self._gens_matrices_auxiliary,
            self._gens_words_auxiliary,
        ) = self._generators_auxiliary()
        if len(self._gens_dict_auxiliary) == 0:  # DEBUG line
            return  # DEBUG line
        verbose("Done computing the auxiliary data.")
        verbose("Computing GAP information...")
        self._compute_gap_information()
        verbose("Done with GAP information...")
        ArithGroup_nf_generic.__init__(
            self,
            base,
            base(1),
            base(1),
            self.level,
            info_magma=None,
            grouptype=grouptype,
            magma=magma,
            timeout=timeout,
            compute_presentation=False,
            **kwargs,
        )

    def _repr_(self):
        return "Gamma0(%s) over %s" % (self.level.gens_reduced()[0], self.F)

    def matrix_to_quaternion(self, x):
        F = self.B
        a, b, c, d = x.list()
        return self.B([(a + d) / 2, (a - d) / 2, (-b - c) / 2, (c - b) / 2])

    def quaternion_to_matrix(self, x):
        try:
            x = x.quaternion_rep
        except AttributeError:
            pass
        ans = sum((a * b for a, b in zip(list(self.B(x)), self.matrix_basis())))
        set_immutable(ans)
        return ans

    @cached_method
    def matrix_basis(self):
        F = self.F
        M = MatrixSpace(F, 2, 2)
        return [M([1, 0, 0, 1]), M([1, 0, 0, -1]), M([0, -1, -1, 0]), M([0, -1, 1, 0])]

    def get_word_rep(self, x):  # nf_matrix_new
        wd_aux = self._get_word_rep_auxiliary(self.G0.quaternion_to_matrix(x))
        iso = self._iso_mapping
        ans = []
        for i in wd_aux:
            if i > 0:
                ans += iso[i - 1]
            else:
                ans += [-o for o in list(reversed(iso[-i - 1]))]
        return ans

    def _compute_gap_information(self):
        gens = [o.quaternion_rep for o in self.G0.gens()]
        relation_words = self.G0.get_relation_words()
        new_generators = self._gens_words_auxiliary
        G1 = FreeGroup(len(gens)).quotient(relation_words).gap()
        G1gens = G1.GeneratorsOfGroup()
        H1 = G1.Subgroup(
            [
                prod(
                    (G1gens[ZZ(i).abs() - 1] ** ZZ(i).sign() for i in wd),
                    G1gens[0] ** 0,
                )
                for wd in new_generators
            ]
        )
        iso = H1.IsomorphismFpGroup()
        H2 = iso.Range()
        H2gens = H2.GeneratorsOfGroup()
        H2relators = H2.RelatorsOfFpGroup()
        # Parse generators of H2 into Sage
        H2genlen = len(H2gens)
        self._final_gens = []
        self.Ugens = []
        for idx, g in enumerate(H2gens):
            update_progress(
                float(idx + 1) / float(H2genlen), "Parsing generators of H2"
            )
            wd = (
                iso.PreImagesRepresentative(g)
                .UnderlyingElement()
                .LetterRepAssocWord()
                .sage()
            )
            self._final_gens.append(wd)
            self.Ugens.append(prod(gens[ZZ(i).abs() - 1] ** ZZ(i).sign() for i in wd))
        self._gens = [
            self.element_class(self, quaternion_rep=g, word_rep=[i + 1], check=False)
            for i, g in enumerate(self.Ugens)
        ]

        H2relatorlen = len(H2relators)
        if H2relatorlen > 0:
            # Parse relators
            self._relation_words = []
            for idx, wd in enumerate(H2relators):
                update_progress(
                    float(idx + 1) / float(H2relatorlen), "Parsing relators for H2"
                )
                self._relation_words.append(
                    wd.UnderlyingElement().LetterRepAssocWord().sage()
                )

        # Calculate final_gens as matrices
        self._iso_mapping = []
        H1gens = H1.GeneratorsOfGroup()
        H1genlen = len(H1gens)
        for idx, g in enumerate(H1gens):
            update_progress(float(idx + 1) / float(H1genlen), "Parsing isomorphism")
            self._iso_mapping.append(
                iso.ImageElm(g).UnderlyingElement().LetterRepAssocWord().sage()
            )
        return

    def _represent_in_coset(self, g, check=False):
        """
        g is an element of Gamma(1). Represent it as h * p, where h in Gamma_0 and p is a rep.
        """
        ## We can read off the class from the bottom row, computing in P(O_F/N)
        c, d = g.row(1)
        P = self.get_P1List()
        N = P.N()
        coset_class = P.normalize(c, d) if self.F == QQ else P.normalize(c, d).tuple()
        rep = self._coset_reps[coset_class]
        h = g * rep.adjugate()
        set_immutable(h)
        if check:
            ## Now check that h really is in Gamma_0(N)
            if self.F == QQ:
                assert h[1][0] % N == 0
            else:
                assert h[1][0] in N
        return h, rep

    @cached_method
    def _generators_auxiliary(self):
        """
        Compute generators for Gamma_0(N) via its right coset representatives in Gamma(1).

        OUTPUT:
            - small_gens_matrices, a dictionary: the keys are matrices A,
                which are generators of the small group, and the values are integers;

            - small_gens_words, a list: the D[A]-th entry is the matrix A written
                as a word in the generators of Gamma(1).

        The words are written in Tietze form, i.e. [1,2,1,-2,-1,2] corr. to
        g * h * g * h^(-1) * g^(-1) * h, where g,h = (ordered) gens of Gamma(1).

        """
        g0gens = self._G0_gens_as_matrices
        small_gens_matrices_dict = (
            {}
        )  ## This will contain the output: matrix form, dictionary with keys the matrices
        small_gens_matrices = []  ## list of the matrices in order
        small_gens_words = []  ## This will contain the output: word form.
        current_index = 0

        ## Loop over all gens of big group
        total_iterations = len(2 * g0gens) * len(self._coset_reps.items())
        iteration = 0
        for g in g0gens + [~g for g in g0gens]:
            ## Loop over all coset reps
            for p in self._coset_reps.values():
                ## compute p*g, represent as h * p_prime for h in subgroup
                h, p_prime = self._represent_in_coset(p * g)
                ## check h is not 1 and not repeating gens or their inverses
                hinv = h.adjugate()
                set_immutable(hinv)
                set_immutable(h)
                iteration += 1
                update_progress(
                    float(iteration) / float(total_iterations),
                    "Computing auxiliary generators",
                )
                if (
                    not h == 1
                    and h not in small_gens_matrices_dict
                    and hinv not in small_gens_matrices_dict
                ):
                    ## This is new. Add h to the dictionary and add one to the index for next time
                    small_gens_matrices_dict[h] = current_index
                    current_index += 1
                    ## also add h to the list of matrices
                    small_gens_matrices.append(h)
                    ## Now solve the word problem
                    word = self.G0.get_word_rep(self.G0.matrix_to_quaternion(h))
                    small_gens_words.append(word)
        return small_gens_matrices_dict, small_gens_matrices, small_gens_words

    def _get_word_rep_auxiliary(self, h, check=False):
        """
        Solve the word problem in the small group Gamma_0(N) in the list of generators output
        by _generators_auxiliary.

        Firstly, we write this as h = 1.h. Then we write h = gh', where g in Gens(G) (so we must be
        able to solve the word problem for G). Then write 1.g = zp', so that
        h = z * p' * h'. Now iterate. We will end up with z_1 z_2 ... z_t p_0, where p_0 = id rep.

        OUTPUT:

        - a list of integers in {-t,-t+1,...,t-1,t}, where the output of _generators_auxiliary is
          [a_1,...,a_t].

        For example::

           h = abc in H, a,b,c in Gens(G)
           h = 1.abc
             = 1ap^(-1) . pbc
             = 1ap^(-1) . pbq^(-1) . qc
             = 1ap^(-1) . pbq^(-1) . qc1^(-1)
             = z1 . z2 . z3, where each zi is in the generating set.
        """
        gens_G = self._G0_gens_as_matrices

        ## Initialise final output
        h_level_N_wp = []

        ## Write h in the generators of g
        h_level0_wp = self.G0.get_word_rep(self.G0.matrix_to_quaternion(h))

        ## We start with p_0 = id representative
        current_p = matrix([[1, 0], [0, 1]])
        set_immutable(current_p)

        ## loop through every generator that appears in the word of h (in G)
        for gen_ind in h_level0_wp:
            ## Compute the generator we're processing
            current_gen = gens_G[ZZ(gen_ind).abs() - 1]
            if ZZ(gen_ind).sign() == -1:
                current_gen = current_gen.adjugate()
            ## Compute the generator and update p_i to p_{i+1}
            h_current, current_p = self._represent_in_coset(current_p * current_gen)
            ## h_current should be one of our generators! As it is of form p'gp^(-1)
            if h_current != 1:  ## check not identity
                try:
                    gen_number = self._gens_dict_auxiliary[h_current]
                    ## Great, we've found a generator. Let's move on
                    ## Compute the index corresponding to this generator
                    ## The generator appearing is not inverse. So append the index
                    h_level_N_wp.append(gen_number + 1)
                except KeyError:
                    ## h_current^(-1) should be in the dictionary
                    h_curr_inv = h_current.adjugate()
                    set_immutable(h_curr_inv)
                    ## Great, we've found a generator. Let's move on
                    ## Compute the index corresponding to this generator
                    gen_number = self._gens_dict_auxiliary[h_curr_inv]
                    ## The generator appearing is an inverse. So append negative the index
                    h_level_N_wp.append(-gen_number - 1)

        ## Check that we have actually solved the word problem correctly
        if check:
            check_h = prod(
                self._gens_matrices_auxiliary[ZZ(i).abs() - 1] ** (ZZ(i).sign())
                for i in h_level_N_wp
            )
            assert check_h == h
        return h_level_N_wp


class ArithGroup_nf_matrix(ArithGroup_nf_kleinian, ArithGroup_matrix_generic):
    @cached_method
    def matrix_to_quaternion(self, x):
        F = self.B
        a, b, c, d = x.list()
        return self.B([(a + d) / 2, (a - d) / 2, (-b - c) / 2, (c - b) / 2])

    @cached_method
    def quaternion_to_matrix(self, x):
        try:
            x = x.quaternion_rep
        except AttributeError:
            pass
        ans = sum((a * b for a, b in zip(list(self.B(x)), self.matrix_basis())))
        set_immutable(ans)
        return ans

    @cached_method
    def matrix_basis(self):
        F = self.F
        M = MatrixSpace(F, 2, 2)
        return [M([1, 0, 0, 1]), M([1, 0, 0, -1]), M([0, -1, -1, 0]), M([0, -1, 1, 0])]

    @cached_method(
        key=lambda self, N, use_magma, return_all, radius, max_elements, force_sign: (
            self,
            N,
            return_all,
        )
    )
    def element_of_norm(
        self,
        N,
        use_magma=False,
        return_all=False,
        radius=None,
        max_elements=None,
        force_sign=None,
    ):  # in nf_matrix
        mat = matrix(2, 2, [self.F.ideal(N).gens_reduced()[0], 0, 0, 1])
        candidate = self.matrix_to_quaternion(mat)
        assert candidate.reduced_norm() == N
        set_immutable(candidate)
        if return_all:
            return [candidate]
        else:
            return candidate

    def non_positive_unit(self):
        mat = matrix(self.F, 2, 2, [-1, 0, 0, 1])
        return self.matrix_to_quaternion(mat)

    def generate_wp_candidates(self, p, ideal_p, **kwargs):  # In ArithGroup_nf_matrix
        initial_wp = kwargs.get("initial_wp")
        if self.level == 1:
            try:
                ans = matrix(self.F, 2, 2, [0, -1, ideal_p.gens_reduced()[0], 0])
            except AttributeError:
                ans = matrix(self.F, 2, 2, [0, -1, ideal_p, 0])
            yield self.matrix_to_quaternion(ans)
        else:
            # Follow Atkin--Li # DEBUG!!!
            if initial_wp is None:
                F = self.F
                p = ideal_p.gens_reduced()[0]
                m = self.level.gens_reduced()[0]
                ideal_m = F.ideal(m)
                w = next(x for x in ideal_m.residues() if p * x - 1 in ideal_m)
                z = -(1 - p * w) / m
                ans = matrix(self.F, 2, 2, [p, 1, p * m * z, p * w])
                assert ans.determinant() == p
                all_initial = [self.matrix_to_quaternion(ans)]
            else:
                all_initial = [self.matrix_to_quaternion(initial_wp)]
            for v1, v2 in cantor_diagonal(
                self.enumerate_elements(random=True),
                self.enumerate_elements(random=True),
            ):
                for tmp in all_initial:
                    yield v1 * tmp * v2
