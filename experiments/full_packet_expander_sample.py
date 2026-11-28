"""Exact full draws on the grouped signed-expander compiler at its original strengths.

Use FullPacketSampler(PacketRing.double(side, a, J, K)).sample() for the
degree-nine family. For a frustrated graph pass a binary reference word with
the certified switched Laplacian margin. The compiler parameters and selector
expander are those of the original construction, as stated in the proof.
"""
from collections import deque
from fractions import Fraction
from itertools import product
from random import Random, SystemRandom

from bounded_activity_chart_choice import choose_chart
from passive_packet_perfect_sample import Block, PacketRing, perfect_gas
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
    def __init__(self, ring, active, raw_center, prefer_raw_tie):
        self.ring = ring
        self.active = active
        self.prefer_raw_tie = prefer_raw_tie
        selectors = frozenset(range(ring.n, ring.cut_start))
        self.center = raw_center | selectors if active else raw_center
        self.empty_mass = ring.mass(self.center)

    def defect_counts(self, marks):
        raw = sum(v < self.ring.n for v in marks)
        selectors = sum(self.ring.n <= v < self.ring.cut_start for v in marks)
        return raw, selectors

    def activity(self, component):
        raw, selectors = self.defect_counts(component)
        if 2*selectors > self.ring.N or (self.active and 2*raw > self.ring.n):
            return Fraction(0)
        mass = self.ring.mass(self.center ^ component)
        return Fraction(mass, self.empty_mass)

    def canonical(self, marks):
        raw, selectors = self.defect_counts(marks)
        if 2*selectors > self.ring.N or (self.active and 2*selectors == self.ring.N):
            return False
        return (not self.active or 2*raw < self.ring.n
                or (2*raw == self.ring.n and self.prefer_raw_tie))


class FullPacketSampler:
    def __init__(self, ring, reference=None):
        self.ring = ring
        center = checked_reference(ring, reference)
        other = frozenset(range(ring.n)) - center
        self.charts = (PacketChart(ring, False, frozenset(), False),
                       PacketChart(ring, True, center, True),
                       PacketChart(ring, True, other, False))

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


def check():
    # Literal transfer symmetry when a printed endpoint variable is complemented.
    from sampler_local_views import mgg_edges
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
    print("Verified 128 literal canonical assignments, 32 signed transfers, "
          "32 expanded mixture identities and 96 complete dilute chart draws.")


if __name__ == "__main__":
    check()
