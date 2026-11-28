"""Literal row recognition, signed planar sector sums and frustrated grid readouts."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import ceil
from random import Random

from crossed_control_rows_on_the_xor_path import CONTROLS, GAIN, PrintedXorRing, chart_remainder
from planar_rewards_from_printed_rows import (
    PlanarSectors, Rewards, control, exp_bounds, gamma_bounds, physical_odds, read_groups, recover,
)
from sat_bit_from_ordered_neutral_cycles import NeutralCutCycles, RepeatedCutOrder


@dataclass
class SquareCut:
    variables: int
    edges: list


class FrustratedSquare(NeutralCutCycles):
    def __init__(self, side, readout, replication=1):
        if side < 2 or readout not in (0, 1) or replication < 1:
            raise ValueError("expected a square grid, a binary readout and positive replication")
        self.m = 2*side*(side-1)
        self.anchor = side+2
        heavy = {(1, 2): 4*self.m, (2, self.anchor): 4*self.m,
                 (1, side+1): self.m, (side+1, self.anchor): self.m}
        rows = []
        for row, col in product(range(side), repeat=2):
            v = row*side+col+1
            for neighbor, parity in ((v+1, row%2), (v+side, 0)):
                if (neighbor == v+1 and col+1 == side) or (neighbor == v+side and row+1 == side):
                    continue
                sign = parity ^ (readout if v == 1 else 0)
                rows.extend([(v, neighbor, sign)]*heavy.get((v, neighbor), 1))
        degree = Counter(i for u, v, _ in rows for i in (u, v))
        degree[self.anchor] += 4*self.m
        sizes = (0, *(3+replication*degree[i] for i in range(1, side**2+1)))
        self._allocate(SquareCut(side**2, rows), replication, sizes, [(self.anchor, 4*self.m)])


def printed_checks():
    words = starts = groups = 0
    for side, desired in product((2, 3, 4), (0, 1)):
        layout = FrustratedSquare(side, desired)
        ring = PrintedXorRing(layout.width, 200000, 190)
        order = RepeatedCutOrder(layout, ring)
        calls = 0
        def raw(position):
            nonlocal calls
            calls += 1
            return ring.row(order.original(position))
        pairs, singles = read_groups(ring, raw)
        first, _, last = layout.layers
        decoded = recover(layout.width, first, last, (pairs, singles))
        expected = Counter((a-1, b-1, s) for a, b, s in layout.cut.edges)
        assert decoded.pairs == expected and decoded.unary == {(layout.anchor-1, 0): 4*layout.m}
        assert layout.width == 6*side**2+52*layout.m-16
        graph = {(u, v): sign for u, v, sign in expected}
        for r, c in product(range(side-1), repeat=2):
            a = r*side+c
            assert graph[a, a+1]^graph[a+1, a+1+side]^graph[a+side, a+side+1]^graph[a, a+side]
        for bits in product((0, 1), repeat=side**2) if side <= 3 else [(i%2 for i in range(side**2))]:
            bits = tuple(bits)
            z = layout.word((0, *bits))
            pair_score, unary_score = decoded.scores(bits)
            assert pair_score == sum(z[a] == z[b] for a, b in pairs)//2
            assert unary_score == sum(z[a] for a in singles)
            words += 1
        starts += calls
        groups += len(pairs)+len(singles)
    return groups, starts, words


def literal_block():
    ring = PrintedXorRing(4, 200000, 190)
    layout = ring.layout(((0, 2), (1, 3)), ())
    # Every genuinely distinct native control tuple, plus every one of the
    # 504^2 work pairs in the first crossed block, independent of the decoder.
    seen = {}
    for i in range(4*CONTROLS):
        row = ring.row(i*ring.repeats)
        assert control(ring, row) == divmod(i, CONTROLS) and row not in seen
        seen[row] = divmod(i, CONTROLS)
    for i, j in product(range(CONTROLS), repeat=2):
        pos = 4*(CONTROLS*i+j)
        assert seen[ring.row(layout.original(pos))] == (0, i)
        assert seen[ring.row(layout.original(pos+1))] == (2, j)
        assert layout.original(pos+2) == ring.work+pos//2
        assert layout.original(pos+3) == ring.work+pos//2+1
    return len(seen), CONTROLS**2


def input_checks():
    ring = PrintedXorRing(4, 2, 2)
    order = ring.layout((), (1,))
    def row(i):
        return ring.row(order.original(i))
    assert read_groups(ring, row, verify_word=True) == ([], [1])
    try:
        read_groups(ring, lambda i: row(0) if i == 20 else row(i), verify_word=True)
    except ValueError as error:
        assert "position 20" in str(error)
    else:
        raise AssertionError("an interior native letter was corrupted")
    # The logical K4 is planar but joining all four field pins to a common
    # anchor makes K5; the extended support must itself be checked.
    complete = Counter({(a, b, 1): 1 for a in range(4) for b in range(a+1, 4)})
    try:
        PlanarSectors(Rewards(4, complete, Counter({(a, 0): 1 for a in range(4)})))
    except ValueError as error:
        assert "nonplanar" in str(error)
    else:
        raise AssertionError("accepted a nonplanar field anchor")
    return ring.total


def partition_checks():
    rng = Random(120511)
    sectors = 0
    for size in range(1, 8):
        for case in range(10):
            pairs, unary = Counter(), Counter()
            for i in range(size):
                if case%3 and i+1 < size:
                    pairs[i, i+1, rng.randrange(2)] += rng.randrange(1, 4)
                if case%3 == 2 and i+2 < size:
                    pairs[i, i+2, rng.randrange(2)] += 2
                pairs[i, i, rng.randrange(2)] += rng.randrange(3)
            for i in {0, size-1}:
                unary[i, rng.randrange(2)] += rng.randrange(3)
            rewards = Rewards(size, pairs, unary)
            instance = PlanarSectors(rewards)
            for q, h in ((F(1), F(1)), (F(5, 4), F(7, 6)), (F(9, 10), F(13, 11))):
                direct = [F(0), F(0)]
                for bits in product((0, 1), repeat=size):
                    s, u = rewards.scores(bits)
                    direct[bits[0]] += q**s*h**u
                assert [instance.mass(i, q, h) for i in (0, 1)] == direct
                sectors += 2
            gamma = F(3, 2)
            cut = instance.cut_capacity(gamma)
            # Integer base-2 activities with log weights (4 gamma^2,4 gamma).
            d0, d1 = (instance.mass(i, 2**9, 2**6) for i in (0, 1))
            assert max(d0/d1, d1/d0) <= 2**int(4*cut)
    return sectors


def local_maps():
    words = 0
    for desired in (0, 1):
        layout = FrustratedSquare(3, desired)
        n, a, m = layout.cut.variables, layout.anchor-1, layout.m
        rewards = Rewards(n, Counter((i-1, j-1, t) for i, j, t in layout.cut.edges),
                          Counter({(a, 0): 4*m}))
        loads = Counter()
        for bits in product((0, 1), repeat=n):
            if bits[0] == desired:
                continue
            s, h = rewards.scores(bits)
            if bits[a]:
                fixed = tuple(1-b for b in bits)
                assert rewards.scores(fixed) == (s, h+4*m)
            else:
                fixed = (desired, 0, *bits[2:])
                s1, h1 = rewards.scores(fixed)
                assert s1-s >= 3*m-1 and h1 == h
            loads[bits[a], fixed] += 1
            words += 1
        assert all(count <= 2-anchor for (anchor, _), count in loads.items())
    return words


def physical_bounds():
    repeats, j = 200000, 190
    theta, zeta, error = chart_remainder(repeats, j, j)
    g = GAIN*theta
    assert zeta <= F(1, 16) and 58*error <= g/8
    assert (2559**repeats << 96) <= 2560**repeats
    for b in (0, 1):
        low, high = gamma_bounds(repeats, b, 160)
        assert F(1, 2) < low < high < 2 and high-low < F(1, 1 << 134)
        for x in (F(0), F(1, 10), g):
            a, c = exp_bounds(x, 128)
            assert a <= 1/(1-x) and c >= 1+x and c-a <= F(3, 1 << 128)
    # A phase-specific native computation for a directly rewarded single
    # orientation. Its leading odds must beat the full physical oscillation.
    unary_ring = PrintedXorRing(24, repeats, j)
    first = [((i, i+1), 6) for i in range(0, 24, 2)]
    last = [((i+1, (i+2)%24), 14) for i in range(0, 24, 2)]
    for mark in (0, 1):
        order = unary_ring.layout((), (mark,))
        lo, hi = physical_odds(unary_ring, lambda i: unary_ring.row(order.original(i)), first, last, j)
        assert (lo > 1+g/2) if mark == 0 else (hi < 1/(1+g/2))
    # A registering 3x3 layout at finite high confidence. Replicas are indexed
    # symbolically, and the local-map guarantee remains valid at replication one.
    rep = ceil(32/g)
    rng = Random(96425)
    probes = 0
    for s in (0, 1):
        layout = FrustratedSquare(3, s, rep)
        ring = PrintedXorRing(layout.width, repeats, j)
        printer = RepeatedCutOrder(layout, ring)
        for _ in range(128):
            term = rng.randrange(len(layout.cut.edges))
            replica = rng.randrange(rep)
            mate = rng.randrange(2)
            block = 2*(term*rep+replica)+mate
            pos = 4*block*CONTROLS**2
            expected = tuple((v+2*replica)^mate for v in layout.term_ports[term])
            assert tuple(control(ring, ring.row(printer.original(pos+i)))[0]
                         for i in (0, 1)) == expected
            probes += 1
        # 4*2^-N < 1, log 3 < 2. The finite physical log odds exceed 180.
        floor = g*rep*(3*layout.m-1)/4-layout.width*error-3
        assert floor > 180
    return theta.denominator.bit_length(), rep.bit_length(), ring.total.bit_length(), int(floor), probes


if __name__ == "__main__":
    print("Native control IDs and exhaustive crossed-pair checks", literal_block(), flush=True)
    print("Rows in validated native permutation with interior mutation control", input_checks(), flush=True)
    print("Decoded switch groups, row queries and orientation words", printed_checks(), flush=True)
    print("Pinned planar partition sums against enumeration", partition_checks(), flush=True)
    print("Wrong orientations with certified repair multiplicities", local_maps(), flush=True)
    print("Physical spacer, replication, row-count bits, log-odds floor and indexed probes",
          physical_bounds(), flush=True)
