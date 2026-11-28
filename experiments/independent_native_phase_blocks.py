"""Exact native partition and sampler for equality blocks joined by equality bridges."""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate, combinations, product
from math import prod
from random import Random, SystemRandom


def _forbid(sites, values):
    """Signed 1-based clause false on this assignment to its three sites."""
    return tuple(-i if x else i for i, x in zip(sites, values))


def _differences(word, edges):
    return sum(((word >> u) ^ (word >> v)) & 1 for u, v in edges)


class _Block:
    def __init__(self, size, edges, t):
        if not isinstance(size, int) or size < 2:
            raise ValueError("each block must have at least two sites")
        if any(not (0 <= u < size and 0 <= v < size and u != v) for u, v in edges):
            raise ValueError("internal edges must join distinct local sites")
        self.size = size
        self.edges = edges
        self.cuts = tuple(_differences(word, edges) for word in range(1 << size))
        # One uniform integer gives the exact word, including deep thermal tails.
        e = len(edges)
        weights = [t.numerator**d * t.denominator**(e - d) for d in range(e+1)]
        self.cdf = tuple(accumulate(weights[d] for d in self.cuts))
        self.partition = F(self.cdf[-1], t.denominator**e)

    def draw(self, rng):
        return bisect_right(self.cdf, rng.randrange(self.cdf[-1]))


class NativePhaseBlocks:
    """Explicit clauses and exact draws for a chain of supplied (size, edges) blocks.

    Local edge indices are zero-based. The rightmost site of each block is
    joined to the leftmost site of the next. Returned complete words list all
    core variables, then all fresh helpers, in printed variable order. The
    exponential preprocessing cost depends only on the largest block size.
    """

    def __init__(self, blocks, t, no=False):
        self.t = F(t)
        if not 0 < self.t <= 1:
            raise ValueError("expected a positive thermal weight at most one")
        self.no = bool(no)
        self.blocks = []
        cache = {}
        for size, edges in blocks:
            key = size, tuple(tuple(edge) for edge in edges)
            if key not in cache:
                cache[key] = _Block(*key, self.t)
            self.blocks.append(cache[key])
        if not self.blocks:
            raise ValueError("expected at least one block")
        self.core_size = sum(b.size for b in self.blocks)
        self.internal_edges = sum(len(b.edges) for b in self.blocks)
        self.bridge_count = len(self.blocks) - 1
        self.num_variables = self.core_size
        self.clauses = []

        def packet(u, v, constant_penalty=False):
            self.num_variables += 1
            sites = (u, v, self.num_variables)
            for x, y, h in product(range(2), repeat=3):
                if constant_penalty or x != y:
                    self.clauses.append(_forbid(sites, (x, y, h)))

        offset = 0
        for block in self.blocks:
            if offset:
                packet(offset, offset + 1)
            for u, v in block.edges:
                packet(offset + u + 1, offset + v + 1)
                if self.no:
                    packet(offset + u + 1, offset + v + 1, constant_penalty=True)
            offset += block.size

        self._rows = []
        for clause in self.clauses:
            mask = sum(1 << (abs(i)-1) for i in clause)
            false_pattern = sum(1 << (-i-1) for i in clause if i < 0)
            self._rows.append((mask, false_pattern))
        self.minimum = self.internal_edges if self.no else 0
        self.core_partition = (prod(b.partition for b in self.blocks)
                               * ((1+self.t)/2)**self.bridge_count)
        self.partition = (self.core_partition * self.t**self.minimum
                          * (1 << (self.num_variables-self.core_size)))

    def loss(self, word):
        if len(word) != self.num_variables or any(x not in (0, 1) for x in word):
            raise ValueError("expected a complete native Boolean word")
        packed = sum(x << j for j, x in enumerate(word))
        return self._literal_loss(packed)

    def _literal_loss(self, packed):
        return sum(packed & mask == pattern for mask, pattern in self._rows)

    def draw(self, rng=None):
        """Sample each symmetric block, then set its orientation using a bridge coin."""
        if rng is None:
            rng = SystemRandom()
        bits = []
        for block in self.blocks:
            word = block.draw(rng)
            if bits:
                error = rng.randrange(self.t.denominator+self.t.numerator) < self.t.numerator
                if (bits[-1] ^ (word & 1)) != error:
                    word ^= (1 << block.size) - 1
            bits.extend((word >> j) & 1 for j in range(block.size))
        return tuple(bits + [rng.randrange(2) for _ in range(self.num_variables-self.core_size)])


def signed_menu(means):
    """Choose one sign per block, simultaneously controlling all given signed means.

    For each component and its negative retain product_j(1+sign_j*m_j/2).
    A fresh fair sign leaves their sum unchanged in expectation. Choosing its
    better value ensures every final product is bounded by twice the menu size.
    """
    means = tuple(tuple(map(F, row)) for row in means)
    if not means or not means[0] or any(len(row) != len(means[0]) for row in means):
        raise ValueError("expected a nonempty rectangular component menu")
    if any(abs(m) > 1 for row in means for m in row):
        raise ValueError("a normalized block mean must lie between -1 and 1")
    rows = means + tuple(tuple(-x for x in row) for row in means)
    potential = [F(1)] * len(rows)
    signs = []
    for j in range(len(means[0])):
        drift = sum(w * row[j] for w, row in zip(potential, rows))
        sign = -1 if drift > 0 else 1
        signs.append(sign)
        potential = [w * (1 + sign * row[j]/2) for w, row in zip(potential, rows)]
    assert sum(potential) <= len(rows)
    return tuple(signs)


TETRAHEDRON = 4, tuple(combinations(range(4), 2))
EDGE = 2, ((0, 1),)


def literal_checks():
    """Sum every complete word, including all helpers, on both promises."""
    words = atoms = 0
    rng = Random(613040)
    for blocks in ((TETRAHEDRON,), (EDGE, EDGE)):
        for no in (False, True):
            model = NativePhaseBlocks(blocks, F(2, 7), no)
            assert all(len(c) == len(set(map(abs, c))) == 3 for c in model.clauses)
            histogram = Counter()
            for packed in range(1 << model.num_variables):
                d = model._literal_loss(packed)
                histogram[d] += 1
                expected = model.minimum
                offset = 0
                for b in model.blocks:
                    expected += b.cuts[(packed >> offset) % (1 << b.size)]
                    if offset:
                        expected += ((packed >> (offset-1)) ^ (packed >> offset)) & 1
                    offset += b.size
                assert d == expected
            assert sum(c * model.t**d for d, c in histogram.items()) == model.partition
            assert min(histogram) == model.minimum
            assert (32*model.minimum >= len(model.clauses)) == no
            words += sum(histogram.values())
            for _ in range(4):
                x = model.draw(rng)
                d = sum(not any(bool(x[abs(i)-1]) == (i > 0) for i in row)
                        for row in model.clauses)
                assert d == model.loss(x)
                atoms += 1
    return words, atoms


def bridge_checks():
    """Sum all independent raw ranks and both error choices on two tetrahedra."""
    class RankTape:
        def __init__(self, ranks):
            self.ranks = iter(ranks)

        def randrange(self, stop):
            rank = next(self.ranks)
            assert 0 <= rank < stop
            return rank

    comparisons = 0
    for t in (F(1, 4), F(1, 2**256)):
        model = NativePhaseBlocks([TETRAHEDRON]*2, t)
        a, b = model.blocks
        # K4 has two global signs, eight singleton defects and six 2+2 cuts.
        assert a.partition == 2 + 8*t**3 + 6*t**4
        masses = Counter()
        for x, y, e in product(range(16), range(16), (0, 1)):
            align = ((x >> 3) ^ y ^ e) & 1
            z = y ^ (15 if align else 0)
            masses[x, z] += t**(a.cuts[x]+b.cuts[y]+e)/(a.partition*b.partition*(1+t))
            # Force one rank in each unflipped local word's CDF interval,
            # then force the bridge and an alternating sequence of helpers.
            tape = RankTape((0 if x == 0 else a.cdf[x-1], 0 if y == 0 else b.cdf[y-1],
                             0 if e else t.numerator,
                             *(i % 2 for i in range(model.num_variables-model.core_size))))
            word = model.draw(tape)
            assert sum(bit << j for j, bit in enumerate(word[:8])) == x + (z << 4)
            assert model.loss(word) == a.cuts[x]+b.cuts[y]+e
        assert sum(masses.values()) == 1
        for (x, y), p in masses.items():
            assert p * model.core_partition == t**(a.cuts[x]+b.cuts[y]+(((x >> 3)^y) & 1))
            comparisons += 1
        padded = NativePhaseBlocks([TETRAHEDRON]*2, t, True)
        assert padded.partition == model.partition*(2*t)**12
    return comparisons


def menu_checks():
    k = 24
    means = [[F(amp * (-1)**(i//period), 4) for i in range(k)]
             for period, amp in ((1, 3), (2, -2), (3, 3), (4, 1), (k, 3), (k, 0))]
    signs = signed_menu(means)
    scores = [sum(s*m for s, m in zip(signs, row)) for row in means]
    assert all(abs(x) <= k/4 for x in scores)
    # The test event fixes all four spins in each block to its selected sign.
    # Marginalizing every fresh native helper gives this exact event mass.
    model = NativePhaseBlocks([TETRAHEDRON]*k, F(1, 4))
    switches = sum(a != b for a, b in zip(signs, signs[1:]))
    target_mass = model.t**switches / model.core_partition
    proposal_mass = sum(prod(((1+s*m)/2)**4 for s, m in zip(signs, row))
                        for row in means) / len(means)
    moment_bound = target_mass**2 / proposal_mass
    assert moment_bound > 1
    # Stretch the signed menu along the genuinely coupled chain. Every component
    # gives mass <= 2^(-4k') to the marked word by AM-GM and its zero signed mean.
    repetitions = 72
    stretched = k * repetitions
    assert all(x == 0 for x in scores)
    assert all(prod(1+s*m for s, m in zip(signs, row)) <= 1 for row in means)
    cold = F(1, 2**256)
    block_z = 2 + 8*cold**3 + 6*cold**4
    assert block_z*(1+cold)/2 <= 1 + 15*cold
    # Binomial(stretched,j) <= stretched^j, hence the full core partition
    # is bounded by a geometric series. All fresh helpers cancel in this event.
    assert 2 / (1-15*stretched*cold) < 3
    cold_bound = F(2**(4*stretched), 9) * cold**(2*switches)
    assert cold_bound == F(2**256, 9)
    return len(means), scores, switches, moment_bound, cold_bound


if __name__ == "__main__":
    words, draws = literal_checks()
    comps = bridge_checks()
    components, scores, switches, bound, cold_bound = menu_checks()
    print(f"{words:,} complete native words, {draws} full draws, {comps} two-tetrahedron core masses")
    print(f"{components} component scores {list(map(str, scores))}, {switches} bridge errors, "
          f"signed-event moment >= {float(bound):.8g}; 1728 cold blocks give >= {cold_bound}")
