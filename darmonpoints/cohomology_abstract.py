######################
##                  ##
##    COHOMOLOGY    ##
##                  ##
######################
import operator
import os
from collections import defaultdict
from itertools import chain, groupby, islice, product, starmap, tee

from sage.algebras.group_algebra import GroupAlgebra
from sage.categories.action import Action
from sage.categories.homset import Hom
from sage.groups.group import AlgebraicGroup
from sage.matrix.constructor import Matrix, block_matrix, column_matrix, matrix
from sage.matrix.matrix_integer_dense import Matrix_integer_dense
from sage.matrix.matrix_space import MatrixSpace
from sage.misc.cachefunc import cached_method
from sage.misc.lazy_attribute import lazy_attribute
from sage.misc.misc_c import prod
from sage.misc.persist import db, db_save
from sage.misc.verbose import verbose
from sage.modules.free_module_element import free_module_element, vector
from sage.modules.module import Module
from sage.parallel.decorate import fork, parallel
from sage.rings.complex_mpfr import ComplexField
from sage.rings.finite_rings.integer_mod_ring import IntegerModRing as Zmod
from sage.rings.laurent_series_ring import LaurentSeriesRing
from sage.rings.number_field.number_field import NumberField, QuadraticField
from sage.rings.padics.factory import Qp, Zp
from sage.rings.padics.precision_error import PrecisionError
from sage.rings.polynomial.polynomial_ring_constructor import PolynomialRing
from sage.rings.real_mpfr import RR, RealField
from sage.structure.element import ModuleElement, MultiplicativeGroupElement
from sage.structure.parent import Parent
from sage.structure.richcmp import op_EQ, op_NE
from sage.structure.sage_object import SageObject, load, save

from .util import *


class CohomologyElement(ModuleElement):
    def __init__(self, parent, data):
        r"""
        Define an element of `H^1(G,V)`

        INPUT:
            - G: a BigArithGroup
            - V: a CoeffModule
            - data: a list

        TESTS::

            sage: from darmonpoints.sarithgroup import BigArithGroup
            sage: from darmonpoints.cohomology_arithmetic import ArithCoh
            sage: G = BigArithGroup(5,6,1,use_shapiro=False,outfile='/tmp/darmonpoints.tmp')
            sage: Coh = ArithCoh(G)
            sage: 2 in Coh.hecke_matrix(13).eigenvalues()
            True
            sage: -4 in Coh.hecke_matrix(7).eigenvalues()
            True
            sage: PhiE = Coh.gen(1)
        """
        G = parent.group()
        V = parent.coefficient_module()
        if isinstance(data, list):
            self._val = [V(o) for o in data]
        elif hasattr(data, "evaluate"):
            self._val = [V(data.evaluate(b)) for b in G.gens()]
        else:
            try:
                self._val = [V(data(b)) for b in G.gens()]
            except TypeError:
                # Assume constant cocycle
                self._val = [V(data) for b in G.gens()]
        ModuleElement.__init__(self, parent)

    def _evaluate_word_tietze(self, word, left_act_by=None):
        if self.parent()._trivial_action:
            return self._evaluate_word_tietze_trivial(tuple(word))
        elif self.parent()._acting_matrix is None:
            return self._evaluate_word_tietze_naive(
                tuple(word), left_act_by=left_act_by
            )
        else:
            return self._evaluate_word_tietze_horner(
                tuple(word), left_act_by=left_act_by
            )

    def values(self):
        return self._val

    def _vector_(self, R=None):
        ambient = self.parent().space()
        ans = vector(sum([list(o) for o in self._val], []))
        return ambient(ambient.V()(ans))

    def _repr_(self):
        return "Cohomology class in %s" % self.parent()

    def _richcmp_(self, right, op):
        r"""
        Compare two cohomology classes by their values on the generators.

        Sage routes ``==`` and ``!=`` through ``_richcmp_``; without this the
        comparison falls back to identity, so that two classes with identical
        values (``2 * c`` and ``c + c``, say) compare as different.

        There is no meaningful order on cohomology classes, so the ordering
        operators are rejected rather than answered arbitrarily.

        TESTS::

            sage: from darmonpoints.sarithgroup import BigArithGroup
            sage: from darmonpoints.cohomology_arithmetic import CohArbitrary
            sage: GS = BigArithGroup(5, 1, 11, base=QQ, grouptype='PSL2', use_shapiro=False, outfile='/tmp/darmonpoints.tmp')
            sage: Coh = CohArbitrary(GS.small_group(), ZZ**1)
            sage: c = Coh.gen(0)
            sage: 2 * c == c + c
            True
            sage: c == c
            True
            sage: c != c
            False
            sage: c == Coh.gen(1)
            False
            sage: c - c == 0
            True
            sage: hash(2 * c) == hash(c + c)
            True
            sage: c < c
            Traceback (most recent call last):
            ...
            TypeError: cohomology classes are not ordered
        """
        if op == op_EQ:
            return self._val == right._val
        if op == op_NE:
            return self._val != right._val
        raise TypeError("cohomology classes are not ordered")

    def __hash__(self):
        r"""
        A hash consistent with :meth:`_richcmp_`.

        Values are not always hashable (Sage vectors have to be immutable
        first), so fall back to a hash that depends only on the parent: that is
        coarser than equality, but never inconsistent with it.
        """
        try:
            return hash((self.parent(), tuple(tuple(o) for o in self._val)))
        except (TypeError, ValueError, AttributeError, NotImplementedError):
            return hash(self.parent())

    def _add_(self, right):
        return self.__class__(
            self.parent(), [a + b for a, b in zip(self._val, right._val)]
        )

    def _sub_(self, right):
        return self.__class__(
            self.parent(), [a - b for a, b in zip(self._val, right._val)]
        )

    def _neg_(self):
        return self.__class__(self.parent(), [-a for a in self._val])

    def _div_(self, right):
        ans = None
        for u, v in zip(self.values(), right.values()):
            if v != 0:
                try:
                    ans = u / v
                    break
                except (IndexError, ZeroDivisionError):
                    pass
        if ans is None:
            raise RuntimeError("It seems that we are trying to divide by 0")
        return ans

    def __rmul__(self, right):
        return self.__class__(self.parent(), [ZZ(right) * a for a in self._val])

    def is_zero(self):
        return self._vector_() == 0

    def valuation(self, p=None):
        try:
            return min([u.valuation(p) for u in self._val])
        except TypeError:
            return min([u.valuation() for u in self._val])

    def pair_with_cycle(self, xi, multiplicative=False):
        if multiplicative:
            return prod(
                self.evaluate(g).pair_with(a, multiplicative=True) for g, a in xi
            )
        else:
            return sum(
                self.evaluate(g).pair_with(a, multiplicative=False) for g, a in xi
            )

    def evaluate(self, x, left_act_by=None, at_identity=False):
        H = self.parent()
        G = H.group()
        if x.parent() is G:
            wd = x.word_rep
        else:
            x = G(x)
            wd = x.word_rep
        if at_identity:
            return self._evaluate_word_tietze_identity(wd, left_act_by=left_act_by)
        else:
            return self._evaluate_word_tietze(wd, left_act_by=left_act_by)

    def check_cocycle_property(self, g1=None, g2=None, function=None):
        H = self.parent()
        G = H.group()
        if function is None:
            function = lambda x: x.is_zero()  # (x == 0)
        if function == -1:
            if g1 is None:
                return [(self._evaluate_word_tietze(r)) for r in G.get_relation_words()]
            else:
                return (
                    self.evaluate(g1 * g2) - self.evaluate(g1) - g1 * self.evaluate(g2)
                )
        else:
            if g1 is None:
                return all(
                    [
                        function(self._evaluate_word_tietze(r))
                        for r in G.get_relation_words()
                    ]
                )
            else:
                return function(
                    self.evaluate(g1 * g2) - self.evaluate(g1) - g1 * self.evaluate(g2)
                )

    def _evaluate_word_tietze_naive(self, word, left_act_by=None):
        G = self.parent().group()
        if len(word) == 0:
            return self.parent().coefficient_module()(0)
        g = word[0]
        if g > 0:
            ans = self._val[g - 1]
            gamma = G.gen(g - 1)
        else:
            g0 = -g - 1
            gamma = G.gen(g0) ** -1
            ans = -(gamma * self._val[g0])
        for g in word[1:]:
            if g > 0:
                ans += gamma * self._val[g - 1]
                gamma = gamma * G.gen(g - 1)
            else:
                g0 = -g - 1
                gamma = gamma * G.gen(g0) ** -1
                ans -= gamma * self._val[g0]
        return ans if left_act_by is None else left_act_by * ans

    def _evaluate_word_tietze_horner(self, word, left_act_by=None):
        r"""
        Evaluate the cocycle at the word, from the right:
        `\Phi(g w) = \Phi(g) + g \Phi(w)`, and `\Phi(g^{-1}) = -g^{-1}\Phi(g)`.

        This only uses the matrices of the generators and their inverses acting
        on vectors, whereas the Fox gradient needs the matrix of every prefix
        of the word.

        TESTS::

            sage: from darmonpoints.sarithgroup import BigArithGroup
            sage: from darmonpoints.cohomology_arithmetic import ArithCoh
            sage: GS = BigArithGroup(5, 1, 11, base=QQ, grouptype='SL2', use_shapiro=True, outfile='/tmp/darmonpoints.tmp')
            sage: f = ArithCoh(GS).gen(0)
            sage: words = [(4,-2,-1,4,1,-4,4), (1,2,-1,3,-2), (2,2,-1,-1,3,4)]
            sage: all(f._evaluate_word_tietze_horner(w) == f._evaluate_word_tietze_foxgradient(w) for w in words)
            True
        """
        HH = self.parent()
        G = HH.group()
        V = HH.coefficient_module()
        if len(word) == 0:
            return V(0)
        if left_act_by is None and hasattr(V, "act_factored"):
            return V(self._evaluate_word_horner_blocks(word))
        if hasattr(self._val[0], "_moments"):
            ff = lambda v: v._moments.lift()
        elif hasattr(self._val[0], "_vector_"):
            ff = lambda v: v._vector_()
        else:
            ff = lambda v: v
        # When the module has the action as a product of two small matrices
        # (BianchiDistributions) use it: it avoids ever forming the dense matrix.
        factored = hasattr(V, "act_factored")
        if factored:
            act = lambda g, v: V.act_factored(HH.generator_acting_factors(g), v)
            modulus = V.work_modulus()
        else:
            act = lambda g, v: HH.generator_acting_matrix(g) * v
            modulus = getattr(V, "_pN", None)
        reduce_ = (
            (lambda v: v.apply_map(lambda x: ZZ(x) % modulus))
            if modulus is not None
            else (lambda v: v)
        )
        ans = None
        for g in reversed(word):
            if g > 0:
                val = ff(self._val[g - 1])
                if ans is None:
                    ans = val
                else:
                    ans = val + act(G.gen(g - 1), ans)
            else:
                g0 = -g - 1
                val = -act(G.gen(g0) ** -1, ff(self._val[g0]))
                ans = val if ans is None else val + act(G.gen(g0) ** -1, ans)
            ans = reduce_(ans)
        if left_act_by is not None:
            ans = act(left_act_by, ans)
        return V(ans)

    def _evaluate_word_horner_blocks(self, word):
        r"""
        The Horner evaluation of ``_evaluate_word_tietze_horner`` for a module
        whose action is a product of two small matrices (BianchiDistributions,
        with ``act_factored``), as a column of moments.

        The moments are kept as a K x K matrix (K the working size of the
        module) during the whole word and reduced with the vectorised ``%``:
        the cost of the generic loop is dominated by converting between
        columns and matrices, by the reductions with ``apply_map``, and by
        looking up the operators by group element (which hashes and compares
        quaternions), not by the multiplications themselves. Here the
        operators are looked up by the integer letters of the word.
        """
        HH = self.parent()
        V = HH.coefficient_module()
        d, K = V._depth, V._work
        mod = V.work_modulus()
        try:
            cache = self._block_cache
        except AttributeError:
            cache = self._block_cache = {}
        kh = HH._kron_kernel(K, mod)

        def block(i):
            v = self._val[i]
            hit = cache.get((i, K))
            if hit is not None and hit[0] is v:
                return hit[1]
            m = Matrix(ZZ, d, d, v._moments.list())
            if K < d:
                m = m.submatrix(0, 0, K, K)
            m = m % mod
            cache[(i, K)] = (v, m)
            return m

        if kh is not None:
            # The compiled loop (see darmonpoints.kronhorner)
            loaded = HH._kron_loaded.get(K)
            if (
                loaded is None
                or loaded[0] is not self
                or any(a is not b for a, b in zip(loaded[1], self._val))
            ):
                kh.set_values([[block(j)] for j in range(len(self._val))])
                HH._kron_loaded[K] = (self, list(self._val))
            ans = kh.weight_two(word)
        else:
            ans = self._horner_blocks_python(word, block, K, mod)
        if K < d:
            out = Matrix(ZZ, d, d)
            out.set_block(0, 0, ans)
            ans = out
        return Matrix(ZZ, d * d, 1, ans.list())

    def _horner_blocks_python(self, word, block, K, mod):
        r"""
        The loop of ``_evaluate_word_horner_blocks`` in Python, used when the
        compiled extension ``kronhorner`` is not available.
        """
        HH = self.parent()
        ans = None
        for g in reversed(word):
            A2, A1T = HH._letter_factors(g, K)
            if g > 0:
                val = block(g - 1)
                ans = val if ans is None else (val + A2 * ans * A1T) % mod
            else:
                b = block(-g - 1)
                if ans is None:
                    ans = (-(A2 * b * A1T)) % mod
                else:
                    ans = (A2 * (ans - b) * A1T) % mod
        return ans

    def _evaluate_word_tietze_foxgradient(self, word, left_act_by=None):
        HH = self.parent()
        G = HH.group()
        V = HH.coefficient_module()

        if len(word) == 0:
            return V(0)
        R = V.base_ring()
        if hasattr(V, "dimension"):
            dim = V.dimension()
            MS = MatrixSpace(R, dim, dim)
        elif hasattr(V, "basis"):
            dim = len(V.basis())
            MS = MatrixSpace(R, dim, dim)
        else:
            MS = lambda x: x
        fgrad = HH.fox_gradient(tuple(word))
        if hasattr(self._val[0], "_moments"):
            ff = lambda v: v._moments.lift()
        elif hasattr(self._val[0], "_vector_"):
            ff = lambda v: v._vector_()
        else:
            ff = lambda v: v
        ans = sum(
            HH.GA_to_local(A, left_act_by) * ff(val) for A, val in zip(fgrad, self._val)
        )
        return V(ans)

    def _evaluate_word_tietze_identity(self, word, left_act_by=None):
        if self.parent()._trivial_action:
            return self._evaluate_word_tietze_trivial_identity(word)

        G = self.parent().group()
        V = self.parent().coefficient_module()

        if len(word) == 0:
            return V(0)[0]
        g = word[0]
        if g > 0:
            ans = self._val[g - 1][0]
            gamma = G.gen(g - 1)
        else:
            g0 = -g - 1
            gamma = G.gen(g0) ** -1
            ans = -self._val[g0].act_and_evaluate_at_identity(gamma)
        for g in word[1:]:
            if g > 0:
                ans += self._val[g - 1].act_and_evaluate_at_identity(gamma)
                gamma = gamma * G.gen(g - 1)
            else:
                g0 = -g - 1
                gamma = gamma * G.gen(g0) ** -1
                ans -= self._val[g0].act_and_evaluate_at_identity(gamma)
        return ans if left_act_by is None else left_act_by * ans

    def _evaluate_word_tietze_trivial(self, word):
        # With the trivial action, the value at a word only depends on the net
        # number of times that each generator appears in it. These counts are
        # cached on the parent, since the same words (e.g. those of the Hecke
        # operators) are evaluated for many cocycles.
        counts = self.parent()._word_letter_counts(word)
        return sum(
            (c * self._val[i] for i, c in counts),
            self.parent().coefficient_module()(0),
        )

    def _evaluate_word_tietze_trivial_identity(self, word):
        return sum(
            (self._val[g - 1][0] if g > 0 else -self._val[-g - 1][0] for g in word),
            self.parent().coefficient_module()(0)[0],
        )


class CohomologyGroup(Module):
    Element = CohomologyElement

    def __init__(self, G, V, action_map=None, **kwargs):
        self._group = G
        self._coeffmodule = V
        onemat = G(1)
        self._gen_pows = []
        self._gen_pows_neg = []
        self._trivial_action = kwargs.get("trivial_action", False)
        if action_map is None:
            if hasattr(V, "dimension"):
                self._acting_matrix = lambda x, y: matrix(
                    V.base_ring(), V.dimension(), V.dimension(), 1
                )
            else:
                self._acting_matrix = None
        else:
            action = ArithAction(G, V, action_map)
            V._unset_coercions_used()
            V.register_action(action)

        if hasattr(V, "acting_matrix"):
            self._acting_matrix = lambda x, y: V.acting_matrix(x, y)
        gens_local = [(g, g**-1) for g in G.gens()]
        GA = GroupAlgebra(G)
        self._GA = GA
        for g, ginv in gens_local:
            self._gen_pows.append([GA(G(1)), GA(g)])
            self._gen_pows_neg.append([GA(G(1)), GA(ginv)])
        Module.__init__(self, base=ZZ)
        return

    def _word_letter_counts(self, word):
        r"""
        The list of pairs ``(i, c)``, with ``c`` nonzero, where ``c`` is the
        number of occurrences of the ``i``-th generator (0-based) in the Tietze
        word ``word`` minus the number of occurrences of its inverse.
        """
        word = tuple(word)
        try:
            cache = self._word_letter_counts_cache
        except AttributeError:
            cache = self._word_letter_counts_cache = {}
        try:
            return cache[word]
        except KeyError:
            pass
        counts = defaultdict(int)
        for g in word:
            if g > 0:
                counts[g - 1] += 1
            else:
                counts[-g - 1] -= 1
        ans = cache[word] = [(i, c) for i, c in sorted(counts.items()) if c != 0]
        return ans

    def generator_acting_matrix(self, g):
        r"""
        The matrix of the action of ``g`` on the coefficient module.

        The results are cached, but the cache is bounded: ``g`` is in general not
        a generator but any monomial of a group algebra element, such as a
        prefix of a long word, and there are many of those.
        """
        try:
            cache = self._generator_acting_matrix_cache
        except AttributeError:
            cache = self._generator_acting_matrix_cache = {}
        try:
            return cache[g]
        except KeyError:
            pass
        V = self.coefficient_module()
        if hasattr(V, "dimension"):
            dim = V.dimension()
        elif hasattr(V, "basis"):
            dim = len(V.basis())
        else:
            dim = None
        ans = self._acting_matrix(g, dim)
        if len(cache) >= 500:
            cache.clear()
        cache[g] = ans
        return ans

    def _kron_kernel(self, K, mod):
        r"""
        The compiled evaluator of ``darmonpoints.kronhorner`` for the working
        size K and the modulus ``mod``, with the factors of all the letters,
        or ``None`` if it is not available.
        """
        try:
            kernels = self._kron_kernels
        except AttributeError:
            kernels = self._kron_kernels = {}
            self._kron_loaded = {}
        key = (K, mod)
        if key in kernels:
            return kernels[key]
        kh = None
        try:
            from .kronhorner import KronHorner
        except ImportError:
            KronHorner = None
        if KronHorner is not None and mod < 2**63:
            n = len(self.group().gens())
            kh = KronHorner(mod, K, n, False)
            for letter in list(range(1, n + 1)) + list(range(-n, 0)):
                kh.set_letter(letter, list(self._letter_factors(letter, K)))
        kernels[key] = kh
        self._kron_loaded.pop(K, None)
        return kh

    def _letter_factors(self, letter, K):
        r"""
        The pair (A2, A1^T), truncated to K x K, of the action of the
        generator ``letter`` (a nonzero integer, as in a Tietze word:
        negative for the inverse of a generator), cached by the letter.
        """
        try:
            cache = self._letter_factors_cache
        except AttributeError:
            cache = self._letter_factors_cache = {}
        try:
            return cache[(letter, K)]
        except KeyError:
            pass
        G = self.group()
        g = G.gen(letter - 1) if letter > 0 else G.gen(-letter - 1) ** -1
        A1, A2 = self.generator_acting_factors(g)
        if K < A1.nrows():
            A1, A2 = A1.submatrix(0, 0, K, K), A2.submatrix(0, 0, K, K)
        ans = (A2, A1.transpose())
        cache[(letter, K)] = ans
        return ans

    def generator_acting_factors(self, g):
        r"""
        The factors of the action of ``g`` on the coefficient module, when it
        has ``acting_factors`` (the action is then a Kronecker product, which
        is much cheaper to store and to apply than its matrix), as used by
        ``V.act_factored``. The results are cached, with a bounded cache.
        """
        try:
            cache = self._generator_acting_factors_cache
        except AttributeError:
            cache = self._generator_acting_factors_cache = {}
        try:
            return cache[g]
        except KeyError:
            pass
        V = self.coefficient_module()
        ans = V.acting_factors(g, V.dimension())
        if len(cache) >= 5000:
            cache.clear()
        cache[g] = ans
        return ans

    def GA_to_local(self, x, g0=None):
        r"""
        Evaluate the group-algebra element ``x`` in the local action.

        TESTS:

        Evaluating a word through the Fox gradient (which goes through this
        method) must agree with the naive evaluation (which does not). Pairing
        ``coefficients()`` with ``monomials()`` by ``zip`` breaks this: the
        former is sorted by the indexing set, the latter is not, so the two
        disagree as soon as the group has a genuine order on its elements --
        which is the case for ``SL2``, but not for ``PSL2``, where every order
        comparison is ``False`` and the bug stays invisible::

            sage: from darmonpoints.sarithgroup import BigArithGroup
            sage: from darmonpoints.cohomology_arithmetic import ArithCoh
            sage: GS = BigArithGroup(5, 1, 11, base=QQ, grouptype='SL2', use_shapiro=True, outfile='/tmp/darmonpoints.tmp')
            sage: f = ArithCoh(GS).gen(0)
            sage: words = [(4,-2,-1,4,1,-4,4), (1,2,-1,3,-2), (2,2,-1,-1,3,4)]
            sage: all(f._evaluate_word_tietze_foxgradient(w) == f._evaluate_word_tietze_naive(w) for w in words)
            True
        """
        # Each coefficient must be paired with its own monomial: coefficients()
        # returns the coefficients sorted by the indexing set, while monomials()
        # follows the (arbitrary) order of the underlying dictionary, so zipping
        # the two scrambles the pairing as soon as x has two distinct coefficients.
        terms = [
            (self.generator_acting_matrix(g), a)
            for g, a in x.monomial_coefficients(copy=False).items()
        ]
        ans = None
        if terms and all(type(M) is Matrix_integer_dense for M, _ in terms):
            try:
                from .moments import matrix_axpy
            except ImportError:
                pass
            else:
                # In place: much cheaper than creating a matrix for each term
                ans = terms[0][0].parent()().__copy__()
                for M, a in terms:
                    matrix_axpy(ans, a, M)
        if ans is None:
            ans = sum((a * M for M, a in terms))
        if g0 is None:
            return ans
        else:
            return self.generator_acting_matrix(g0) * ans

    def group(self):
        return self._group

    def coefficient_module(self):
        return self._coeffmodule

    @cached_method
    def space(self):
        r"""
        Calculates the space of cocyles modulo coboundaries, as a Z-module.

        TESTS:

        sage: from darmonpoints.sarithgroup import *
        sage: from darmonpoints.cohomology_abstract import *
        sage: from darmonpoints.ocmodule import *
        sage: GS = BigArithGroup(5, 6,1,use_shapiro=False,outfile='/tmp/darmonpoints.tmp')
        sage: G = GS.large_group()
        sage: V = OCVn(5,1)
        sage: Coh = CohomologyGroup(G,V)
        """
        verb = get_verbose()
        set_verbose(0)
        V = self.coefficient_module()
        R = V.base_ring()
        Vdim = V.dimension()
        G = self.group()
        gens = G.gens()
        ambient = R ** (Vdim * len(gens))
        # Now find the subspace of cocycles
        A = Matrix(R, Vdim * len(gens), 0)
        for nr, r in enumerate(G.get_relation_words()):
            set_verbose(verb)
            verbose("Processing relation word %s" % nr)
            set_verbose(0)
            Alist = [
                MatrixSpace(R, Vdim, Vdim)(self.GA_to_local(o))
                for o in self.fox_gradient(tuple(r))
            ]
            newA = block_matrix(Alist, nrows=1)
            A = A.augment(newA.transpose())
        A = A.transpose()
        cocycles = ambient.submodule(
            [ambient(o) for o in A.right_kernel_matrix().rows()]
        )
        gmat = block_matrix(
            [self._acting_matrix(g, Vdim) - 1 for g in G.gens()], nrows=len(G.gens())
        )
        coboundaries = cocycles.submodule([ambient(o) for o in gmat.columns()])
        ans = cocycles.quotient(coboundaries)
        set_verbose(verb)
        return ans

    @cached_method
    def dimension(self):
        try:
            return len([o for o in self.space().invariants() if o == 0])
        except AttributeError:
            return self.space().rank()

    def zero(self):
        return self.element_class(
            self, [self._coeffmodule(0) for g in range(len(self.group().gens()))]
        )

    def _an_element_(self):
        return self.zero()

    def _element_constructor_(self, x):
        return self.element_class(self, x)

    def _coerce_map_from_(self, S):
        if isinstance(S, CohomologyGroup):
            return True
        else:
            return False

    @cached_method
    def gen(self, i):
        vi = self.space().gen(i)
        try:
            vi = vi.lift()
        except AttributeError:
            pass
        vi = list(vi)
        V = self.coefficient_module()
        Vdim = V.dimension()
        data = [V(vi[i : i + Vdim]) for i in range(0, len(vi), Vdim)]
        return self.element_class(self, data)

    def gens(self):
        return [self.gen(i) for i in range(self.dimension())]

    def _repr_(self):
        return "H^1(G,V), with G being %s and V = %s" % (
            self.group(),
            self.coefficient_module(),
        )

    @cached_method
    def fox_gradient(self, word, red=None):
        if red is None:
            red = lambda x: x
        V = self.coefficient_module()
        h = self.get_gen_pow(0, 0, red)
        ans = [self._gen_pows[0][0].parent()(0) for o in self.group().gens()]
        if len(word) == 0:
            return ans
        word = tietze_to_syllables(word)
        lenword = len(word)
        for j in range(lenword):
            i, a = word[j]
            ans[i] += h * self.get_fox_term(i, a, red)
            ans[i] = red(ans[i])
            if j < lenword - 1:
                h = red(h * self.get_gen_pow(i, a, red))
        return ans

    def get_gen_pow(self, i, a, red=None):
        if red is None:
            red = lambda x: x
        if a == 0:
            return self._gen_pows[0][0]
        elif a > 0:
            genpows = self._gen_pows[i]
        else:
            genpows = self._gen_pows_neg[i]
            a = -a
        while len(genpows) <= a:
            tmp = genpows[1] * genpows[-1]
            genpows.append(red(tmp))
        return genpows[a]

    def get_fox_term(self, i, a, red=None):
        if red is None:
            red = lambda x: x
        if a == 1:
            return self._gen_pows[i][0]
        elif a == -1:
            return -self._gen_pows_neg[i][1]
        elif a > 1:
            genpows = self._gen_pows[i]
            ans = genpows[0] + genpows[1]
            for o in range(a - 2):
                ans = red(ans)
                ans = genpows[0] + genpows[1] * ans
            return red(ans)
        elif a < -1:
            a = -a
            genpows = self._gen_pows_neg[i]
            ans = genpows[0] + genpows[1]
            for o in range(a - 2):
                ans = red(ans)
                ans = genpows[0] + genpows[1] * ans
            ans = -genpows[1] * ans
            return red(ans)

    def eval_at_genpow(self, i, a, v, red=None):
        if red is None:
            red = lambda x: x
        V = v._val[i].parent()
        v = v._val[i]._val
        if a == 1:
            return V(v)
        elif a == -1:
            return V(-(self._gen_pows_neg[i][1] * v))
        elif a > 1:
            genpows = self._gen_pows[i]
            ans = V(v + genpows[1] * v)
            for o in range(a - 2):
                ans.reduce_mod()
                ans = V(v) + V(genpows[1] * ans._val)
            return ans.reduce_mod()
        elif a < -1:
            a = -a
            genpows = self._gen_pows_neg[i]
            ans = V(v) + V(genpows[1] * v)
            for o in range(a - 2):
                ans.reduce_mod()
                ans = V(v) + V(genpows[1] * ans._val)
            ans = V(-genpows[1] * ans._val)
            return ans.reduce_mod()

    @cached_method
    def hecke_matrix(self, l, use_magma=True, g0=None):  # l can be oo
        dim = self.dimension()
        R = self.coefficient_module().base_ring()
        M = matrix(R, dim, dim, 0)
        for j, cocycle in enumerate(self.gens()):
            # Construct column j of the matrix
            verbose(
                "Constructing column %s/%s of the hecke matrix for prime %s"
                % (j, dim, l)
            )
            fvals = self.apply_hecke_operator(cocycle, l, use_magma=use_magma, g0=g0)
            M.set_column(j, list(vector(fvals)))
        return M
