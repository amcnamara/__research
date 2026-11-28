"""Print proper grid instances and check compressed private-cycle sums and true native draws."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from affine_orbit_tests_for_native_pair_merges import insert
from check_affine_xor_path_evidence import direct_loss
from check_planar_cold_clause_partition import grid, grid_rows, pair_rows
from counted_boundaries_on_a_private_clause_cycle import (
    BITS, COLD, CountedClauseCycle, CyclePacket, edge_count_histogram, polynomial_counts,
)
from planar_cold_clause_partition import characters
from semilinear_shift_grouping import xor_clauses


def forbidden(names, bits):
    return tuple(-v if b else v for v, b in zip(names, bits))


def positive_packets(core, marks, flips=None):
    fresh = 1+max(abs(v) for r in core for v in r)
    n = len(marks)
    packets = []
    for i, (u, v) in enumerate(marks):
        left, right, z = fresh+i, fresh+(i+1)%n, fresh+n+i
        rows = tuple(sorted(xor_clauses((u, v, z), 0)))
        rows += tuple(forbidden((z, left, right), (1, x, 1-x)) for x in BITS)
        packets.append(CyclePacket((u, v), left, right, (z,), rows))
    if flips is None:
        return tuple(core), tuple(packets)
    def switch(rows):
        return tuple(tuple(-v if abs(v) in flips else v for v in row) for row in rows)
    return switch(core), tuple(CyclePacket(p.edge, p.left, p.right, p.helpers, switch(p.rows)) for p in packets)


def common_rank(core, packets):
    residual = tuple(row for p in packets for row in p.rows)
    names = {abs(v) for row in (*core, *residual) for v in row}
    def vectors(rows):
        labels, coefficients = characters(rows, names)
        shifts = {v: 1 << j for j, v in enumerate(labels)}
        return [sum(shifts[v] for v in scope) for scope, w in coefficients.items() if scope and w]
    def rank(rows):
        basis = {}
        for row in rows:
            insert(basis, row)
        return len(basis)
    a, b = vectors(core), vectors(residual)
    return rank(a)+rank(b)-rank(a+b)


def small_native(rng):
    edges = ((1, 2), (2, 3), (3, 4), (1, 4))
    core = tuple(r for i, (a, b) in enumerate(edges) for z in ((0, 1), (1, 0))
                 for r in pair_rows(a, b, z, 5+i))
    controls = words = draws = empty = 0
    for flips in (None, {1, 4, 6, 9, 11, 12}):
        printed, packs = positive_packets(core, edges[:3], flips)
        law = CountedClauseCycle(printed, packs)
        assert law.commuting and common_rank(printed, packs) == 3
        active = (1, 2, 3, 4, *(p.left for p in packs), *(p.helpers[0] for p in packs))
        atoms = []
        for bits in product(BITS, repeat=len(active)):
            x = dict(zip(active, bits)) | dict.fromkeys(range(5, 9), 0)
            atoms.append((x, direct_loss(law.clauses, x)))
        words += len(atoms)
        for j in range(14):
            pins = {i: rng.randrange(2) for i in rng.sample(range(len(law.core.edges)), j % 5)}
            def matches(x):
                return all(x[law.core.edges[i][0]] ^ x[law.core.edges[i][1]] == b for i, b in pins.items())
            expected = Counter(score for x, score in atoms if matches(x))
            expected = {d: n << 4 for d, n in expected.items()}
            assert law.histogram(pins) == expected
            controls += 1
            if not expected:
                empty += 1
                continue
            for eta, cutoff in ((COLD, None), (F(1), min(expected)), (F(2, 3), min(expected)+1)):
                x = law.draw(eta, rng, max_loss=cutoff, pins=pins)
                assert x.keys() == atoms[0][0].keys() and matches(x)
                assert cutoff is None or direct_loss(law.clauses, x) <= cutoff
                assert law.partition(eta, max_loss=cutoff, pins=pins) == sum(
                    n*eta**d for d, n in expected.items() if cutoff is None or d <= cutoff)
                draws += 1
    return words, controls, draws, empty


def grid_checks(rng):
    checked = []
    for side in (2, 3, 6):
        edges = grid(side)[0]
        n = len(edges)//2
        for no in BITS:
            core, packs = positive_packets(grid_rows(side, no, False), edges[:n])
            law = CountedClauseCycle(core, packs)
            assert common_rank(core, packs) == n and len(law.types) == 1 and law.commuting
            assert len(law.clauses) == 15*len(edges)
            assert max(Counter(abs(v) for row in law.clauses for v in row).values()) <= 64
            if side == 2:
                grid_seen = Counter()
                for bits in product(BITS, repeat=(side+1)**2):
                    d = [bits[u-1] ^ bits[v-1] for u, v in edges]
                    grid_seen[no*len(edges)+(1 if no else 3)*sum(d), sum(d[:n])] += 1
                expected = Counter()
                # Independent literal private enumeration on one canonical word per count.
                private = [p.left for p in packs]+[p.helpers[0] for p in packs]
                by_count = []
                for c in range(n+1):
                    hs = Counter()
                    b = [int(i < c) for i in range(n)]
                    for z in product(BITS, repeat=len(private)):
                        score = sum((z[n+i] != b[i])+z[n+i]*(z[i] != z[(i+1)%n]) for i in range(n))
                        hs[score] += 1
                    by_count.append(hs)
                for (g, c), ways in grid_seen.items():
                    for cost, private_n in by_count[c].items():
                        expected[g+cost] += (ways*private_n) << (6*len(edges))
                assert law.histogram() == dict(expected)
                assert min(expected) == no*len(edges)
                sample = law.draw(COLD, rng)
                assert direct_loss(law.clauses, sample) == min(expected)
                if not no:
                    passing = law.draw(F(1), rng, max_loss=(len(law.clauses)-1)//16)
                    assert 16*direct_loss(law.clauses, passing) < len(law.clauses)
                pairs = edges[0], edges[(side+1)*side-2]
                count = Counter()
                for bits in product(BITS, repeat=(side+1)**2):
                    d = [bits[u-1] ^ bits[v-1] for u, v in edges]
                    mass = COLD**(no*len(edges)+(1 if no else 3)*sum(d))
                    mass *= sum(mult*COLD**s for s, mult in by_count[sum(d[:n])].items())
                    count[tuple(bits[a-1] ^ bits[b-1] for a, b in pairs)] += mass
                assert count[0, 0]*count[1, 1] > count[0, 1]*count[1, 0]
            checked.append((len(law.clauses), n, no))
    return checked


if __name__ == "__main__":
    rng = Random(64100)
    print("Literal old words, signed pinned histograms, conditional draws and empty fibers",
          small_native(rng), flush=True)
    print("Native grid rows, independent common rank and NO flag", grid_checks(rng), flush=True)
