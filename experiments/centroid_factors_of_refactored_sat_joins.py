"""Count and restore a signed CNF join using the full quadratic map on its shared bits."""

from dataclasses import dataclass
from itertools import combinations
from math import prod
from operator import index as integer_index

from carry_rank_through_the_boolean_verifier import LiteralQuadraticFiber
from frobenius_fiber_contrasts import project
from quadratic_root_rank_for_closed_additions import QuadraticFiber
from semilinear_shift_grouping import bits, compose, independent, linear, solver


def units(n):
    return tuple(1 << i for i in range(n))


def section(columns):
    """Use a linear section on the image, returning also the unrepresented remainder."""
    pivots, free = {}, []

    def reduce(value, word=0):
        for k in sorted(pivots, reverse=True):
            if value >> k & 1:
                col, lift = pivots[k]
                word, value = word ^ lift, value ^ col
        return word, value

    for i, col in enumerate(columns):
        lift, remainder = reduce(col, 1 << i)
        if remainder:
            pivots[remainder.bit_length()-1] = remainder, lift
        else:
            free.append(lift)
    return reduce, tuple(free)


def coefficients(n, q):
    """Transpose a quadratic output into rows, one bit per square-free monomial."""
    c = q(0)
    slopes = [q(e) ^ c for e in units(n)]
    columns = [c] + slopes
    for i, j in combinations(range(n), 2):
        columns.append(q((1 << i) ^ (1 << j)) ^ slopes[i] ^ slopes[j] ^ c)
    rows = {}
    for j, col in enumerate(columns):
        for i in bits(col):
            rows[i] = rows.get(i, 0) ^ (1 << j)
    return tuple(independent(rows.values()))


@dataclass(frozen=True)
class Summary:
    boundary: tuple
    rows: tuple
    free: int

    def join(self, other):
        if self.boundary != other.boundary:
            raise ValueError("use one global list of shared labels")
        return Summary(self.boundary, tuple(independent(self.rows + other.rows)),
                       self.free + other.free)

    def evaluate(self, x):
        n = len(self.boundary)
        # Upper triangle in lexicographic order.
        monomials = 1 | (x << 1)
        k = n + 1
        for i in range(n):
            if x >> i & 1:
                monomials |= (x >> (i+1)) << k
            k += n - i - 1
        return project(self.rows, monomials)


class ClauseBlock:
    """First eliminate affine private equations, then any remaining linear private bits."""

    def __init__(self, boundary, rows):
        boundary = tuple(boundary)
        if len(set(boundary)) != len(boundary):
            raise ValueError("repeated boundary name")
        self.rows = tuple(tuple(r) for r in rows)
        source = LiteralQuadraticFiber(self.rows, names=boundary)
        self.names = source.variables
        indices = {v: i for i, v in enumerate(self.names)}
        exposed = tuple(1 << indices[v] for v in boundary)
        private = sorted(set(units(source.dimension)) - set(exposed))
        low = source.slopes[0]
        solve, kernel = section(low[e.bit_length()-1] for e in private)
        directions = [linear(private, d) for d in kernel]

        def affine(x):
            visible = linear(exposed, x)
            shift, remainder = solve(source.constant[0] ^ linear(low, visible))
            return visible ^ linear(private, shift), remainder

        def high(x, h):
            return source._evaluate(affine(x)[0] ^ linear(directions, h))[1]

        # Test the mixed and private-private polar columns before removing h.
        n = len(exposed)
        shifts = [high(0, e) ^ high(0, 0) for e in units(len(kernel))]
        for j, col in enumerate(shifts):
            if any(high(x, 1 << j) ^ high(x, 0) != col for x in units(n)) or any(
                high(0, (1 << j) ^ e) ^ high(0, e) != col for e in units(j)
            ):
                raise ValueError("a private direction still interacts nonlinearly")

        finish, free = section(shifts)

        def residual(x):
            _, omitted = finish(high(x, 0))
            return omitted | (affine(x)[1] << source.groups)

        self.summary = Summary(boundary, coefficients(n, residual), len(free))

        def lift(x, index):
            word, left = affine(x)
            h, right = finish(high(x, 0))
            if left or right or not 0 <= index < (1 << len(free)):
                raise ValueError("no such completion")
            word ^= linear(directions, h ^ linear(free, index))
            result = {v: word >> i & 1 for i, v in enumerate(self.names)}
            if not all(any(result[abs(t)] == (t > 0) for t in r) for r in self.rows):
                raise ArithmeticError("original clause failed")
            return result

        self.lift = lift


def _maps(matrix, d, s):
    def columns(y, n):
        return tuple(y >> (n*i) & ((1 << n)-1) for i in range(n))
    return columns(matrix, d), columns(matrix >> (d*d), s)


def _pack(columns, height):
    return sum(x << (height*i) for i, x in enumerate(columns))


def centroid_factors(d, s, q, *, polar_only=False):
    """Full, radical-free polar required. Return the primitive input/output projections."""
    if not s:
        return []
    u = units(d)
    c = q(0)
    slopes = [q(e) ^ c for e in u]
    polar = [[q(x ^ y) ^ c ^ slopes[i] ^ slopes[j] for j, y in enumerate(u)]
             for i, x in enumerate(u)]
    packed = [_pack(row, s) for row in polar]
    if len(independent(packed)) != d or len(independent(sum(polar, []))) != s:
        raise ValueError("first reduce the polar radical and affine equations")
    # Unknowns are columns of A and B. Equate T(Ae_i,e_j) with B T(e_i,e_j).
    columns = [p << (s*d*i) for i in range(d) for p in packed]
    for k in range(s):
        locations = sum(((p >> k) & 1) << (s*(d*i+j))
                        for i, row in enumerate(polar) for j, p in enumerate(row))
        columns.extend(locations << j for j in range(s))
    center = solver(columns)[1]

    def errors(element):
        a, b = _maps(element, d, s)
        test = 0 if polar_only else _pack([q(v) ^ c ^ linear(b, z) for v, z in zip(a, slopes)], s)
        square = _pack(compose(a, a), d) | (_pack(compose(b, b), s) << (d*d))
        return test | ((square ^ element) << (s*d))

    # Both errors are linear on the centroid. Do not enumerate its elements.
    fixed = solver([errors(z) for z in center])[1]
    projections = [(u, units(s))]
    for mask in fixed:
        a, b = _maps(linear(center, mask), d, s)
        finer = []
        for x, y in projections:
            first, second = compose(x, a), compose(y, b)
            if any(first):
                finer.append((first, second))
            if first != x:
                finer.append((tuple(i ^ j for i, j in zip(x, first)),
                              tuple(i ^ j for i, j in zip(y, second))))
        projections = finer
    assert len(projections) == len(fixed)
    return projections


class _Factor(QuadraticFiber):
    def _fiber(self, origin, basis):
        # A short prefix tail can be cheaper to list than its characters.
        if len(basis) <= self.rank + 2:
            return sum(project(self.masks, self.residual(origin ^ linear(basis, i))[1]) == 0
                       for i in range(1 << len(basis)))
        return super()._fiber(origin, basis)


class FactoredJoin:
    """All nonboundary names must be disjoint. Numerical work waits for count/unrank."""

    def __init__(self, boundary, blocks):
        boundary = tuple(boundary)
        if len(set(boundary)) != len(boundary) or any(type(v) is not int or v < 1 for v in boundary):
            raise ValueError("expected distinct positive integer boundary labels")
        self.blocks = tuple(ClauseBlock(boundary, block) for block in blocks)
        seen = set()
        self.summary = Summary(tuple(boundary), (), 0)
        for block in self.blocks:
            private = set(block.names) - set(self.summary.boundary)
            if seen.intersection(private):
                raise ValueError("duplicate private label")
            seen.update(private)
            self.summary = self.summary.join(block.summary)
        self.core = core = QuadraticFiber(len(self.summary.boundary), len(self.summary.rows),
                                          lambda x: (0, self.summary.evaluate(x)))
        self.parts = []
        if core.empty or not core.rank:
            return

        def q(x):
            return project(core.masks, self.summary.evaluate(core.origin ^ linear(core.basis, x)))

        self.parts = self._factorize(len(core.basis), core.rank, q)

    def _factorize(self, d, s, q):
        def component(a, b):
            ux, uy = independent(a), independent(b)
            inverse, _ = solver(uy)
            def local(x):
                return 0, inverse(linear(b, q(linear(ux, x))))
            return ux, _Factor(len(ux), len(uy), local)

        return [component(a, b) for a, b in centroid_factors(d, s, q)]

    @property
    def ranks(self):
        return tuple(p.rank for _, p in self.parts)

    def count(self):
        if self.core.empty:
            return 0
        free = self.summary.free + self.core.free_radical_bits
        if not self.core.rank:
            free += len(self.core.basis)
        return prod(p.count() for _, p in self.parts) << free

    def unrank(self, index=0):
        index = integer_index(index)
        if not 0 <= index < self.count():
            raise IndexError("witness outside the joined fiber")
        core = self.core
        word = 0
        if not core.rank:
            index, word = divmod(index, 1 << len(core.basis))
        for ux, p in self.parts:
            index, digit = divmod(index, p.count())
            word ^= linear(ux, p.unrank_bits(digit))
        return self._restore(word, index)

    def _restore(self, word, index):
        """Lift reduced coordinates and the index of the free completion."""
        core = self.core
        word = core.origin ^ linear(core.basis, word)
        for masks, directions, inverse, free in reversed(core.radical_steps):
            index, digit = divmod(index, 1 << len(free))
            correction = inverse(project(masks, self.summary.evaluate(word)))
            word ^= linear(directions, correction ^ linear(free, digit))
        assert self.summary.evaluate(word) == 0
        answer = {v: word >> i & 1 for i, v in enumerate(self.summary.boundary)}
        for block in self.blocks:
            index, digit = divmod(index, 1 << block.summary.free)
            answer.update(block.lift(word, digit))
        assert not index
        return answer
