"""Exact full draws on the grouped signed-expander compiler at its original strengths.

Use FullPacketSampler(PacketRing.double(side, a, J, K)).sample() for the
degree-nine family and FullPacketSampler.joined_regions(side, a, J, K).sample()
for the two indexed Margulis regions. For a frustrated graph pass a binary
reference word with the certified switched Laplacian margin. The compiler
parameters and selector expander are those of the original construction.
"""
from collections import deque
from fractions import Fraction
from functools import cached_property
from itertools import product
from math import isqrt
from random import Random, SystemRandom

from bounded_activity_chart_choice import choose_chart
from passive_packet_perfect_sample import Block, PacketRing, perfect_gas
from sampler_local_views import joined_edges, mgg_edges
from source_ground_certificates import is_psd


ACTIVITY_BOUND = Fraction(1, 1 << 28)


def checked_reference(ring, word):
    """Recover a consistent gauge when omitted, and certify the raw cut margin."""
    adjacent = [[] for _ in range(ring.n)]
    work = [block for block in ring.blocks if block.kind == "work"]
    for block in work:
        u, v = block.sites[:2]
        if u == v:
            raise ValueError("raw edges must be loopless")
        adjacent[u].append((v, block.required_parity))
        adjacent[v].append((u, block.required_parity))
    if max(map(len, adjacent)) > 12:
        raise ValueError("the certified raw degree bound is twelve")
    if word is None:
        word = [None] * ring.n
        word[0] = 0
        queue = deque([0])
        while queue:
            u = queue.popleft()
            for v, parity in adjacent[u]:
                expected = word[u] ^ parity
                if word[v] is None:
                    word[v] = expected
                    queue.append(v)
                elif word[v] != expected:
                    raise ValueError("supply the reference word on a frustrated graph")
    if len(word) != ring.n or any(bit not in (0, 1) for bit in word):
        raise ValueError("the reference must label every raw site")

    # Integer multiple of L_c - (4/5)(I - 11'/n).
    n = ring.n
    certificate = [[4 - 4*n*int(i == j) for j in range(n)] for i in range(n)]
    for block in work:
        u, v = block.sites[:2]
        signed = 5*n if word[u] ^ word[v] == block.required_parity else -5*n
        certificate[u][u] += signed
        certificate[v][v] += signed
        certificate[u][v] -= signed
        certificate[v][u] -= signed
    if not is_psd(certificate):
        raise ValueError("the raw signed Laplacian does not certify the required margin")
    return frozenset(i for i, bit in enumerate(word) if bit)


class PacketChart:
    def __init__(self, ring, active, raw_center, prefer_raw_tie=False, *, regional_ties=None):
        self.ring = ring
        self.active = active
        self.prefer_raw_tie = prefer_raw_tie
        selectors = frozenset(range(ring.n, ring.cut_start))
        self.center = raw_center | selectors if active else raw_center
        self.caps = [(selectors, not active)]
        if active:
            if regional_ties is None:
                regional_ties = ((frozenset(range(ring.n)), prefer_raw_tie),)
            self.caps.extend(regional_ties)

    @cached_property
    def empty_mass(self):
        return self.ring.mass(self.center)

    def defect_counts(self, marks):
        raw = sum(v < self.ring.n for v in marks)
        selectors = sum(self.ring.n <= v < self.ring.cut_start for v in marks)
        return raw, selectors

    def activity(self, component):
        if not self.within_caps(component, canonical=False):
            return Fraction(0)
        mass = self.ring.mass(self.center ^ component)
        return Fraction(mass, self.empty_mass)

    def within_caps(self, marks, canonical):
        for region, accept_tie in self.caps:
            twice_defects = 2 * len(region.intersection(marks))
            if twice_defects > len(region):
                return False
            if canonical and twice_defects == len(region) and not accept_tie:
                return False
        return True

    def canonical(self, marks):
        return self.within_caps(marks, canonical=True)


class FullPacketSampler:
    def __init__(self, ring, reference=None):
        self.ring = ring
        center = checked_reference(ring, reference)
        other = frozenset(range(ring.n)) - center
        self.charts = (PacketChart(ring, False, frozenset(), False),
                       PacketChart(ring, True, center, True),
                       PacketChart(ring, True, other, False))

    @classmethod
    def joined_regions(cls, side, repeat, coupling, spacer):
        """Build the indexed equality graph with one cross edge per 64 raw pairs."""
        if side < 8 or side % 8:
            raise ValueError("the regional side length must be a positive multiple of eight")
        size = side**2
        edges = joined_edges(side)
        selector_side = isqrt(2*size + 2*len(edges) - 1) + 1
        ring = PacketRing(2*size, edges, selector_side**2, mgg_edges(selector_side),
                          repeat, coupling, spacer, raw_parities=[0] * len(edges))
        # The indexed matching has a separate cut certificate within each half.
        # Its two mixed reference words do not obey the global margin check.
        sampler = cls.__new__(cls)
        sampler.ring = ring
        sampler.charts = cls._regional_charts(ring)
        return sampler

    @staticmethod
    def _regional_charts(ring):
        midpoint = ring.n // 2
        regions = (frozenset(range(midpoint)), frozenset(range(midpoint, ring.n)))
        charts = [PacketChart(ring, False, frozenset())]
        for phases in product(range(2), repeat=2):
            center = frozenset().union(*(region for region, phase in zip(regions, phases) if phase))
            ties = [(region, phase == 0) for region, phase in zip(regions, phases)]
            charts.append(PacketChart(ring, True, center, regional_ties=ties))
        return tuple(charts)

    def sample(self, rng=None):
        """Return raw bits, selectors, private bits and every physical ternary spin."""
        rng = SystemRandom() if rng is None else rng
        weights = [chart.empty_mass for chart in self.charts]
        activities = [chart.activity for chart in self.charts]
        while True:
            index = choose_chart(self.ring.ports, activities, weights, rng)
            selected = self.charts[index]
            collection = perfect_gas(self.ring.ports, selected.activity, ACTIVITY_BOUND, rng)
            marks = frozenset().union(*collection)
            if selected.canonical(marks):
                booleans = frozenset(v for v in selected.center ^ marks
                                     if v < self.ring.cut_start)
                return self.ring.complete(booleans, rng)


def check_regional_charts():
    # Print the smallest permitted geometry and inspect its actual matching sites.
    sampler = FullPacketSampler.joined_regions(8, 1, 1, 1)
    ring = sampler.ring
    work = [block for block in ring.blocks if block.kind == "work"]
    crossings = [b.sites[:2] for b in work if b.sites[0] // 64 != b.sites[1] // 64]
    assert crossings == [(0, 64)] and all(b.required_parity == 0 for b in work)
    assert ring.N >= ring.n + 2 * len(work) and max(map(len, ring.ports)) <= 48
    assert len(sampler.charts) == 5

    # On literal packets test every spin word, both selector phases and their tie.
    edges = [(0, 1), (2, 3), (0, 2)]
    ring = PacketRing(4, edges, 10, [(0, 1)], 1, 1, 1, raw_parities=[0]*3)
    charts = FullPacketSampler._regional_charts(ring)
    assignments = 0
    for raw_bits in product(range(2), repeat=4):
        raw = frozenset(i for i, bit in enumerate(raw_bits) if bit)
        expected_center = frozenset(i for pair in ((0, 1), (2, 3))
                                    if all(raw_bits[j] for j in pair) for i in pair)
        for selector_count in (0, 5, 10):
            selectors = frozenset(range(4, 4 + selector_count))
            for opened in (frozenset(), frozenset({ring.cut_start + 1})):
                actual = raw | selectors | opened
                kept = [c for c in charts if c.canonical(c.center ^ actual)]
                assert len(kept) == 1
                chart, = kept
                assert chart.active == (selector_count > 5)
                if chart.active:
                    assert chart.center.intersection(range(4)) == expected_center
                marks = actual ^ chart.center
                assert chart.activity(marks) * chart.empty_mass == ring.mass(actual)
                assignments += 1
    # A whole flipped region is only half of the raw system. It exceeds its own cap.
    assert all(c.activity(frozenset({0, 1})) == 0 for c in charts[1:])
    # A component may reach a regional tie even in a chart that loses the final tie.
    for c in charts[1:]:
        tie = frozenset({0, 2})
        assert c.activity(tie) > 0
        assert c.canonical(tie) == (not c.center.intersection(range(4)))
    return assignments


def check():
    regional = check_regional_charts()
    # Literal transfer symmetry when a printed endpoint variable is complemented.
    raw = [(0, 1)]
    neg = PacketRing(2, raw, 4, mgg_edges(2), 1, 1, 1)
    pos = PacketRing(2, raw, 4, mgg_edges(2), 1, 1, 1, raw_parities=[0])
    for ring, reference in ((neg, (0, 1)), (pos, (0, 0))):
        sampler = FullPacketSampler(ring, reference)
        for word in product(range(2), repeat=ring.cut_start):
            actual = frozenset(i for i, bit in enumerate(word) if bit)
            mass = ring.mass(actual, summed_cuts=True)
            kept = [c for c in sampler.charts if c.canonical(c.center ^ actual)]
            assert len(kept) == 1 and mass > 0
        assert checked_reference(ring, None) == sampler.charts[1].center.intersection(range(2))
    for word in product(range(2), repeat=4):
        v = frozenset(i for i, bit in zip((0, 1, 4, 5), word) if bit)
        for cut in (frozenset(), frozenset({neg.cut_start + 2})):
            # With all selectors active both mirrored raw pins have the same control.
            active = frozenset(range(2, neg.cut_start))
            assert pos.mass(v | active | cut) == neg.mass((v ^ {1}) | active | cut)
        assert pos.blocks[2].control_values(v) == neg.blocks[2].control_values(v ^ {1})

    # Scaled finite gas for complete end-to-end draws with a certified small envelope.
    class DiluteRing:
        n, N, cut_start = 2, 2, 4
        ports = tuple(tuple(j for j in range(5) if j != i) for i in range(5))
        blocks = (Block("work", (0, 1, 2, 3)),)

        @staticmethod
        def mass(marked):
            raw_word = marked.intersection((0, 1))
            selectors = len(marked.intersection((2, 3)))
            small = Fraction(1, 1 << 35)
            if selectors == 0:
                weight = small ** len(raw_word)
            elif selectors == 1:
                weight = small ** 5
            else:
                weight = {frozenset((0,)): 3, frozenset((1,)): 7}.get(raw_word, small)
            return weight * (small if 4 in marked else 1)

        @staticmethod
        def complete(booleans, rng):
            return booleans

    toy = DiluteRing()
    sampler = FullPacketSampler(toy)
    for word in product(range(2), repeat=len(toy.ports)):
        actual = frozenset(i for i, bit in enumerate(word) if bit)
        reconstructed = 0
        for chart in sampler.charts:
            marks = chart.center ^ actual
            if chart.canonical(marks):
                activity = chart.activity(marks) if marks else Fraction(1)
                assert activity <= ACTIVITY_BOUND ** len(marks)
                reconstructed += chart.empty_mass * activity
        assert reconstructed == toy.mass(actual)
    rng = Random(42017)
    draws = [sampler.sample(rng) for _ in range(96)]
    assert {frozenset(), frozenset((0, 2, 3)), frozenset((1, 2, 3))} <= set(draws)

    class RegionalDiluteRing(DiluteRing):
        @staticmethod
        def mass(marked):
            if {2, 3} <= marked:
                weight = 2 + int(0 in marked) + 2 * int(1 in marked)
                return weight * (Fraction(1, 1 << 35) if 4 in marked else 1)
            return DiluteRing.mass(marked)

    regional_sampler = FullPacketSampler(RegionalDiluteRing())
    regional_sampler.charts = FullPacketSampler._regional_charts(regional_sampler.ring)
    samples = {regional_sampler.sample(rng) for _ in range(96)}
    assert {c.center for c in regional_sampler.charts} <= samples
    print("Verified 128 literal canonical assignments, 32 signed transfers, "
          "32 expanded mixture identities and 96 complete dilute chart draws. "
          f"Verified {regional} five-chart literal assignments, 96 five-chart dilute "
          "draws, and the indexed side-eight layout.")


if __name__ == "__main__":
    check()
