"""Print proper grid instances and check compressed private-cycle sums and true native draws."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from affine_orbit_tests_for_native_pair_merges import insert
from check_affine_xor_path_evidence import direct_loss
from check_planar_cold_clause_partition import grid, grid_rows, pair_rows
from counted_boundaries_on_a_private_clause_cycle import (
    BITS, COLD, IDENTITY, CountedClauseCycle, CyclePacket, matrix_product, trace_order_witness,
)
from planar_cold_clause_partition import characters
from semilinear_shift_grouping import xor_clauses


def forbidden(names, bits):
    return tuple(-v if b else v for v, b in zip(names, bits))


def positive_packets(core, marks, flips=None, reset=False):
    fresh = 1+max(abs(v) for r in core for v in r)
    n = len(marks)
    packets = []
    for i, (u, v) in enumerate(marks):
        left, right, z = fresh+i, fresh+(i+1)%n, fresh+n+i
        rows = tuple(sorted(xor_clauses((u, v, z), 0)))
        rows += tuple(forbidden((z, left, right), (1, x, 1-x)) for x in BITS)
        if reset:
            rows += tuple(forbidden((z, left, right), (0, x, 1)) for x in BITS)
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


def small_native(rng, reset):
    edges = ((1, 2), (2, 3), (3, 4), (1, 4))
    core = tuple(r for i, (a, b) in enumerate(edges) for z in ((0, 1), (1, 0))
                 for r in pair_rows(a, b, z, 5+i))
    controls = words = draws = empty = ranks = 0
    for flips in (None, {1, 4, 6, 9, 11, 12}):
        printed, packs = positive_packets(core, edges[:3], flips, reset)
        law = CountedClauseCycle(printed, packs)
        assert law.commuting == (not reset) and law.trace_witness is None and common_rank(printed, packs) == 3
        active = (1, 2, 3, 4, *(p.left for p in packs), *(p.helpers[0] for p in packs))
        atoms = []
        for bits in product(BITS, repeat=len(active)):
            x = dict(zip(active, bits)) | dict.fromkeys(range(5, 9), 0)
            atoms.append((x, direct_loss(law.clauses, x)))
        words += len(atoms)
        for bits in product(BITS, repeat=4):
            core_word = dict(zip(range(1, 5), bits)) | dict.fromkeys(range(5, 9), 0)
            suffix = law.suffixes(core_word)
            groups = {}
            for x, score in atoms:
                if core_word.items() <= x.items():
                    level = score-direct_loss(printed, x)
                    groups.setdefault(level, set()).add(tuple(x[v] for v in active[4:]))
            for level, wanted in groups.items():
                decoded = set()
                for j in range(len(wanted)):
                    x = law.at_private_rank(core_word, level, j, suffix)
                    decoded.add(tuple(x[v] for v in active[4:]))
                assert decoded == wanted
                ranks += len(wanted)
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
    return words, controls, draws, empty, ranks


def grid_checks(rng, reset):
    checked = []
    for side in (2, 3, 6):
        edges = grid(side)[0]
        n = len(edges)//2
        for no in BITS:
            core, packs = positive_packets(grid_rows(side, no, False), edges[:n], reset=reset)
            law = CountedClauseCycle(core, packs)
            assert common_rank(core, packs) == n and len(law.types) == 1 and law.trace_witness is None
            assert law.commuting == (not reset)
            assert len(law.clauses) == (15+reset)*len(edges)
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
                        score = sum((z[n+i] != b[i])+z[n+i]*(z[i] != z[(i+1)%n])+
                                    reset*(1-z[n+i])*z[(i+1)%n] for i in range(n))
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


def trace_checks(rng):
    a, b = (2, 1, 1, 1), (1, 1, 1, 2)
    word, _, _ = trace_order_witness((a, b))
    assert len(word) == 2
    ab, ba = matrix_product(a, b), matrix_product(b, a)
    abab, abba = matrix_product(ab, ab), matrix_product(ab, ba)
    assert (abab[0]+abab[3], abba[0]+abba[3]) == (34, 38)
    tests = passing = 0
    for j in range(32):
        matrices = []
        for _ in range(3):
            if j % 2:
                a, b = rng.randrange(1, 10), rng.randrange(1, 10)
                matrices.append((a, 12-a, b, 12-b))
            else:
                matrices.append(tuple(rng.randrange(1, 10) for _ in range(4)))
        witness = trace_order_witness(matrices)
        by_counts = {}
        changed = False
        for length in range(1, 7):
            for word in product(range(3), repeat=length):
                value = IDENTITY
                for i in word:
                    value = matrix_product(value, matrices[i])
                tr = value[0]+value[3]
                changed |= tr != by_counts.setdefault(tuple(word.count(x) for x in range(3)), tr)
                tests += 1
        assert changed == (witness is not None)
        passing += int(witness is None)
    assert passing >= 16
    return tests, passing


if __name__ == "__main__":
    rng = Random(64100)
    print("Trace words and order-independent alphabets", trace_checks(rng), flush=True)
    for reset in (False, True):
        print("Reset, literal words, signed pinned histograms, full draws, empty fibers and private ranks",
              reset, small_native(rng, reset), flush=True)
        print("Native grid rows, independent common rank and NO flag", grid_checks(rng, reset), flush=True)
