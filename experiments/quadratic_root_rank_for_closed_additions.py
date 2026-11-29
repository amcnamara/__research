"""Exact closed-addition counts and tree acceptance from the quadratic carry equations."""

from fractions import Fraction as F
from itertools import combinations
from operator import index as integer_index
from random import SystemRandom

from frobenius_fiber_contrasts import gauss_sum
from root_support_on_mixed_quaternary_additions import CertifiedTreeDraw, ClosedQuaternaryLaw
from semilinear_shift_grouping import bits, kernel, linear, solver


def _project(rows, x):
    return sum(((r & x).bit_count() % 2) << j for j, r in enumerate(rows))


def _planes(digits):
    return tuple(sum(((v >> k) & 1) << i for i, v in enumerate(digits)) for k in (0, 1))


class QuadraticFiber:
    """Reduce affine and quadratic binary equations and count or unrank their common zeros."""

    def __init__(self, dimension, groups, residual):
        self.residual = residual
        self.dimension = dimension
        self.groups = groups
        self.origin = 0
        self.basis = [1 << i for i in range(self.dimension)]
        self.masks = [1 << i for i in range(self.groups)]
        self.rank = self.affine_rank = self.low_rank = self.radical_rank = 0
        self.radical_steps = []
        self.free_radical_bits = 0
        self.empty = False
        self._total = None
        low, _ = self.residual(0)
        columns = [self.residual(unit)[0] ^ low for unit in self.basis]
        self.low_rank = self._restrict_affine(columns, low)
        while self.masks and not self.empty:
            self._extract_linear_carries()
            if self.empty or not self.masks or not self._integrate_radical():
                break
        self.rank = len(self.masks)

    def _restrict_affine(self, columns, rhs):
        solve, kernel = solver(columns)
        solution = solve(rhs)
        if solution is None:
            self.empty = True
        else:
            self.origin ^= linear(self.basis, solution)
            self.basis = [linear(self.basis, x) for x in kernel]
        return len(columns)-len(kernel)

    def _polar(self):
        constant = self.residual(self.origin)[1]
        singles = [self.residual(self.origin ^ b)[1] ^ constant for b in self.basis]
        for i, j in combinations(range(len(self.basis)), 2):
            pair = self.residual(self.origin ^ self.basis[i] ^ self.basis[j])[1]
            yield i, j, pair ^ constant ^ singles[i] ^ singles[j]

    def _integrate_radical(self):
        columns = [0]*len(self.basis)
        for i, j, polar in self._polar():
            projected = _project(self.masks, polar)
            columns[i] |= projected << (j*len(self.masks))
            columns[j] |= projected << (i*len(self.masks))
        _, radical = solver(columns)
        if not radical:
            return False
        directions = [linear(self.basis, x) for x in radical]
        pivots = {x.bit_length()-1 for x in radical}
        self.basis = [b for j, b in enumerate(self.basis) if j not in pivots]
        constant = self.residual(self.origin)[1]
        changes = [_project(self.masks, self.residual(self.origin ^ r)[1] ^ constant)
                   for r in directions]
        inverse, free = solver(changes)
        self.radical_steps.append((self.masks, directions, inverse, free))
        self.radical_rank += len(changes)-len(free)
        self.free_radical_bits += len(free)
        self.masks = [linear(self.masks, v) for v in kernel(changes, len(self.masks))]
        return True

    def _extract_linear_carries(self):
        while self.masks:
            constant = self.residual(self.origin)[1]
            singles = [self.residual(self.origin ^ b)[1] ^ constant for b in self.basis]
            quadratic = [0]*len(self.masks)
            for k, (_, _, polar) in enumerate(self._polar()):
                for t in bits(_project(self.masks, polar)):
                    quadratic[t] |= 1 << k
            dependencies = solver(quadratic)[1]
            if not dependencies:
                break
            masks = [linear(self.masks, x) for x in dependencies]
            dependent = {x.bit_length()-1 for x in dependencies}
            self.masks = [m for j, m in enumerate(self.masks) if j not in dependent]
            cols = [_project(masks, x) for x in singles]
            self.affine_rank += self._restrict_affine(cols, _project(masks, constant))
            if self.empty:
                return

    def _fiber(self, origin, basis):
        d = len(basis)
        total = 1 << d
        for selected in range(1, 1 << self.rank):
            mask = linear(self.masks, selected)
            def value(z):
                word = origin ^ linear(basis, z)
                return (mask & self.residual(word)[1]).bit_count() % 2
            total += gauss_sum(d, value)
        return total >> self.rank

    def count(self):
        if self._total is None:
            self._total = (0 if self.empty else
                           self._fiber(self.origin, self.basis) << self.free_radical_bits)
        return self._total

    def unrank_bits(self, index):
        index = integer_index(index)
        if not 0 <= index < self.count():
            raise IndexError("index outside the satisfying register words")
        index, radical_index = divmod(index, 1 << self.free_radical_bits)
        word = self.origin
        for j, bit in enumerate(self.basis):
            count = self._fiber(word, self.basis[j+1:])
            if index >= count:
                index -= count
                word ^= bit
        for masks, directions, inverse, free in reversed(self.radical_steps):
            radical_index, child = divmod(radical_index, 1 << len(free))
            solution = inverse(_project(masks, self.residual(word)[1]))
            word ^= linear(directions, solution ^ linear(free, child))
        return word


class DigitCarryFiber(QuadraticFiber):
    """Add per-digit contributions in parallel binary planes, with one carry per equation."""

    def __init__(self, terms, shift, groups):
        self.terms = terms
        self.shift = shift
        super().__init__(2*len(terms), groups, self._digit_residual)

    def _digit_residual(self, word):
        low, high = self.shift
        for values in self.terms:
            a, b = values[word & 3]
            high ^= b ^ (a & low)
            low ^= a
            word >>= 2
        return low, high


class QuadraticRootLaw(DigitCarryFiber, CertifiedTreeDraw):
    """Build the closed-network root chart and price its 2^rank character sums."""

    def __init__(self, rows, *, names=None):
        self.law = ClosedQuaternaryLaw(rows, names=names)
        terms = [tuple(map(_planes, values)) for values in self.law.contributions]
        shift = _planes(tuple(-t % 4 for t in self.law.target))
        super().__init__(terms, shift, len(self.law.roots))

    def tree_floor(self):
        """A lower bound when the root is feasible, with known affine contradictions excluded."""
        if self.empty:
            return F(0)
        exponent = 2*self.groups-2-self.low_rank-self.radical_rank-self.affine_rank-2*self.rank
        return min(F(1), F(2)**exponent)

    def unrank(self, index):
        word = self.unrank_bits(index)
        digits = ((e, (word >> (2*j)) & 3) for j, e in enumerate(self.law.free))
        return self.law._finish(digits, self.law.order, self.law.pivot)

    def draw(self, rng=None):
        if not self.count():
            raise ValueError("the root equation is infeasible")
        rng = SystemRandom() if rng is None else rng
        return self.law.named_word(self.unrank(rng.randrange(self.count())),
                                   rng.getrandbits(len(self.law.padding)))

    def tree_draw(self, rng=None):
        if not self.count():
            raise ValueError("the root equation is infeasible")
        return super().draw(rng)

    def physical_sampler(self, retained, *, tolerance=None):
        if not self.count():
            raise ValueError("a balanced witness completion requires a satisfiable input")
        return super().physical_sampler(retained, tolerance=tolerance)
