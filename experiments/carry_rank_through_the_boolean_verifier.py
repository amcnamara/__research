"""Count, unrank and decode SAT witnesses using the quadratic equations of signed triples."""

from collections import Counter, defaultdict
from operator import index as integer_index
from random import SystemRandom

from quadratic_root_rank_for_closed_additions import QuadraticFiber
from semilinear_shift_grouping import bits
from single_order_quaternary_witnesses import DirectBooleanPrint


def _coefficients(sites, truth):
    """Return the multilinear monomials of a truth table on up to three coordinates."""
    values = [(truth >> word) & 1 for word in range(1 << len(sites))]
    for j in range(len(sites)):
        for word in range(len(values)):
            if word & (1 << j):
                values[word] ^= values[word ^ (1 << j)]
    return [tuple(sites[j] for j in bits(mask)) for mask, value in enumerate(values) if value]


class LiteralQuadraticFiber(QuadraticFiber):
    """Named solutions of a signed 3-CNF with a unique helper only for each solitary hole."""

    def __init__(self, rows, *, names=()):
        rows = tuple(tuple(row) for row in rows)
        if any(len(row) != 3 or any(type(x) is not int or not x for x in row) for row in rows):
            raise ValueError("expected signed nonzero integer triples")
        supplied = tuple(names)
        if any(type(x) is not int or x < 1 for x in supplied):
            raise ValueError("declared variable names must be positive integers")
        self.variables = tuple(sorted(set(supplied) | {abs(x) for row in rows for x in row}))
        positions = {v: i for i, v in enumerate(self.variables)}
        forbidden = defaultdict(int)
        for row in rows:
            if any(-lit in row for lit in row):
                continue
            sites = tuple(sorted({positions[abs(x)] for x in row}))
            negative = {positions[-lit] for lit in row if lit < 0}
            corner = sum(1 << j for j, site in enumerate(sites) if site in negative)
            forbidden[sites] |= 1 << corner

        self.helper_count = 0
        equations = []
        for sites, holes in sorted(forbidden.items()):
            if len(sites) < 3 or holes.bit_count() % 2 == 0:
                equations.append(_coefficients(sites, holes))
                continue
            first = holes & -holes
            others = holes ^ first
            if others:
                equations.append(_coefficients(sites, others))
                equations.append(_coefficients(sites, first | (others & -others)))
                continue
            corner = first.bit_length()-1
            helper = len(self.variables)+self.helper_count
            self.helper_count += 1
            # The helper records agreement with the first two bits of the forbidden corner.
            product_error = sum(1 << w for w in range(8)
                                if (w >> 2) != int((w & 3) == (corner & 3)))
            equations.append(_coefficients((*sites[:2], helper), product_error))
            equations.append(_coefficients((sites[2], helper), 1 << (2+(corner >> 2))))

        dimension = len(self.variables)+self.helper_count
        self.constant = [0, 0]
        self.slopes = [[0]*dimension, [0]*dimension]
        self.cross = [dict() for _ in range(dimension)]
        sizes = [0, 0]
        for equation in equations:
            plane = int(any(len(term) == 2 for term in equation))
            entry = 1 << sizes[plane]
            sizes[plane] += 1
            for term in equation:
                if not term:
                    self.constant[plane] |= entry
                elif len(term) == 1:
                    self.slopes[plane][term[0]] |= entry
                else:
                    i, j = sorted(term)
                    self.cross[i][j] = self.cross[i].get(j, 0) | entry
        super().__init__(dimension, sizes[1], self._evaluate)

    def _evaluate(self, word):
        low, high = self.constant
        for i in bits(word):
            low ^= self.slopes[0][i]
            high ^= self.slopes[1][i]
            for j, vector in self.cross[i].items():
                if word & (1 << j):
                    high ^= vector
        return low, high

    def _polar(self):
        """Accumulate the polar coefficients on the current affine basis, omitting its zeros."""
        forms = [0]*self.dimension
        for j, direction in enumerate(self.basis):
            for i in bits(direction):
                forms[i] |= 1 << j
        pairs = defaultdict(int)
        for i, neighbors in enumerate(self.cross):
            for j, vector in neighbors.items():
                a, b = forms[i], forms[j]
                for u in bits(a | b):
                    row = (b if a & (1 << u) else 0) ^ (a if b & (1 << u) else 0)
                    for v in bits((row >> (u+1)) << (u+1)):
                        pairs[u, v] ^= vector
        for (u, v), vector in pairs.items():
            if vector:
                yield u, v, vector

    def unrank(self, index):
        word = self.unrank_bits(index)
        return sum(((word >> j) & 1) << (v-1) for j, v in enumerate(self.variables))

    def outside(self, references):
        """Return a named satisfying word outside the supplied finite list, or None."""
        excluded = set(references)
        for j in range(min(self.count(), len(excluded)+1)):
            word = self.unrank(j)
            if word not in excluded:
                return word
        return None

    def draw(self, rng=None):
        if not self.count():
            raise ValueError("the formula has no satisfying assignment")
        rng = SystemRandom() if rng is None else rng
        return self.unrank(rng.randrange(self.count()))


def _row_multiset(rows):
    return Counter(tuple(sorted(row)) for row in rows)


def _passes(rows, named):
    return all(any(((named >> (abs(lit)-1)) & 1) == int(lit > 0) for lit in row) for row in rows)


class CompiledVerifierWitnesses:
    """Use the supplied original verifier to contract the degree-three printer's unique gates."""

    def __init__(self, formula, guard=None, *, rows=None):
        self.formula = tuple(tuple(clause) for clause in formula)
        self.printer = DirectBooleanPrint(self.formula, guard)
        self.rows = self.printer.rows()
        if rows is not None and _row_multiset(rows) != _row_multiset(self.rows):
            raise ValueError("the received signed row multiset differs from the specified compiler image")
        self.chart = LiteralQuadraticFiber(self.formula)
        self.references = [self.printer.named_word(self.printer.digits(0, 0, 0))]
        if guard is None:
            ones = (1 << len(self.chart.variables))-1
            self.references.append(self.printer.named_word(self.printer.digits(1, 1, ones)))

    def count(self):
        return self.chart.count()+len(self.references)

    def unrank(self, index):
        j = integer_index(index)
        if not 0 <= j < self.count():
            raise IndexError("index outside the compiled witness set")
        if j < len(self.references):
            return self.references[j]
        original = self.chart.unrank_bits(j-len(self.references))
        old = original & ((1 << len(self.chart.variables))-1)
        return self.printer.named_word(self.printer.digits(0, 1, old))

    def decode(self, named):
        """Verify every source row and return the original named assignment, or None for a reference."""
        if named < 0 or named.bit_length() > self.printer.width or not _passes(self.rows, named):
            raise ValueError("the supplied word fails the degree-three verifier")
        if named in self.references:
            return None
        switch, old = self.printer.read(named)
        original = sum(((old >> j) & 1) << (v-1) for j, v in enumerate(self.chart.variables))
        if switch != 1 or not _passes(self.formula, original):
            raise ValueError("the projected word fails the original Boolean verifier")
        return original

    def witness(self):
        if not self.chart.count():
            return None
        named = self.unrank(len(self.references))
        return self.decode(named), named

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        return self.unrank(rng.randrange(self.count()))


class UniformOrChainWitnesses:
    """One quadratic equation with equal fibers over every word of a growing pure print."""

    def __init__(self, width):
        if type(width) is not int or width < 2:
            raise ValueError("the OR chain requires at least two input bits")
        self.width = width
        self.mask = (1 << width)-1
        self.formula = []
        last = 1
        for j in range(2, width+1):
            output = width+j-1
            sites = (last, j, output)
            for a in (0, 1):
                for b in (0, 1):
                    bad = (a, b, 1-(a | b))
                    self.formula.append(tuple(-v if bit else v for v, bit in zip(sites, bad)))
            last = output
        for a in (1, -1):
            for b in (2, -2):
                self.formula.append((last, a, b))
        self.printer = DirectBooleanPrint(self.formula)

    def decode(self, x, y):
        if not 0 <= x <= self.mask or not 0 <= y <= self.mask or (x & y).bit_count() % 2:
            raise ValueError("the two binary vectors must be in range and orthogonal")
        if not x:
            phase = y & 1
            old = (1 << len(self.printer.logic.variables))-1 if phase else 0
            return self.printer.named_word(self.printer.digits(phase, phase, old))
        old = x
        for j in range(2, self.width+1):
            old |= int(bool(x & ((1 << j)-1))) << (self.width+j-2)
        return self.printer.named_word(self.printer.digits(0, 1, old))

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        while True:
            x, y = rng.getrandbits(self.width), rng.getrandbits(self.width)
            if not (x & y).bit_count() % 2:
                return self.decode(x, y)
