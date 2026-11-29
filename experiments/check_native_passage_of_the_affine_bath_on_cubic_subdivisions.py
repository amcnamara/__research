"""Direct exterior passage on coupled signed four-site marks at the original degree."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from affine_heat_bath_on_received_signed_marks import (
    AffineMarkBath, PENALTY, native_heat_bath_word, power_bounds,
)
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from check_weak_filter_on_the_original_marked_sat_lift import DEGREE
from css_regular_recognition import linear_solve
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from one_marked_row_comparison_at_every_lifted_pivot import MarkedComparisons, rename_marks, row_marks
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def subdivision(base_edges, length, low):
    if length < 1 or length % 2 != 1:
        raise ValueError("each path must have positive odd length")
    degrees = Counter(v for edge in base_edges for v in edge)
    assert set(degrees.values()) == {3}
    n = max(degrees) + 1
    edges = []
    for left, right in base_edges:
        path = [left, *range(n, n+length-1), right]
        n += length-1
        edges.extend((a, b, low*(1+j%2)) for j, (a, b) in enumerate(zip(path, path[1:])))
    weighted = Counter()
    for a, b, copies in edges:
        weighted[a] += copies
        weighted[b] += copies
    assert len(weighted) == n and set(weighted.values()) == {3*low}
    return n, edges


def torus(q):
    cell = lambda i, j: 2*((i % q)*q+j % q)
    return [(cell(i, j), 1+cell(i+di, j+dj)) for i in range(q) for j in range(q)
            for di, dj in ((0, 0), (1, 0), (0, 1))]


def checked_margins():
    low = DEGREE//3
    scale = 1 << 136
    a, _ = power_bounds(PENALTY, 2*low//64, 136)
    _, b = power_bounds(PENALTY, low-2*(low//64), 136)
    assert F(a, scale) > F(22, 100) and F(b, scale) < F(1, 10**19)
    safe = F(1, 10**19)
    fair = F(1, 64) + safe + F(1, 2)*F(89, 100)**12 + F(12, 151)
    worst = F(1, 64) + safe + F(89, 100)**20 + F(20, 151)
    assert fair < F(221, 1000) and worst < F(246, 1000)
    mass = [F(comb(14, i)*3**(14-i), 4**14) for i in range(15)]
    extra = {(a, b): sum(p*q*min(i+a, j+b) for i, p in enumerate(mass)
                          for j, q in enumerate(mass))
             for a, b in product((0, 1), repeat=2)}
    mu = F(405989817103029675, 144115188075855872)
    coefficient = F(1564232384641751, 144115188075855872)
    phases = 0
    for frame, zu, zv in product(range(16), (0, 1), (0, 1)):
        total = F(0)
        for u0, v0, mate in product((0, 1), repeat=3):
            # Order the four local bits u0,u1,v0,v1. Both literals on lane 0 flip in its mate.
            vals = (u0, u0^zu, v0, v0^zv)
            a, b, c, d = (bit ^ ((frame >> j) & 1) ^ (mate and j in (0, 2))
                          for j, bit in enumerate(vals))
            total += extra[int(not (a or c)), int(not (b or d))] / 8
        mismatch = 1 ^ (frame.bit_count() % 2) ^ zu ^ zv
        assert total == mu + (2*mismatch-1)*coefficient
        phases += 1
    assert mu - coefficient/2 < F(45, 16) - F(8, 10000)
    assert (1-4*worst)*(1-(mu-coefficient/2)/F(45, 16)) > F(1, 200000)
    return float(fair), float(worst), phases


def large_graph_traces():
    results = []
    for q in (3, 4, 5):
        n, edges = subdivision(torus(q), 101, DEGREE//3)
        rng = Random(1731 + q)
        counts = {}
        # Random majority signs need not be simultaneous cut values.
        for u, v, total in edges:
            pair = (total-total//64, total//64)
            counts[(1 << u) | (1 << v)] = pair if rng.randrange(2) else pair[::-1]
        bath = AffineMarkBath(n, counts)
        assert bath.rank == n-1
        x = rng.getrandbits(n)
        initial = bath.failures(x)
        for _ in range(12):
            draw = bath.step(x, rng)
            x = draw.word
        population = sum(r for _, _, r in edges)
        final = bath.failures(x)
        assert 100*final < 23*population
        results.append((q, len(edges), len(edges)-bath.rank, population, initial, final,
                        draw.retained_rank, draw.fresh_rank))
    return results


def printed_templates(mode):
    small = 24
    n, edges = subdivision(list(combinations(range(4), 2)), 5, small//3)
    rng = Random(21103)
    planted = {i: rng.randrange(2) for i in range(1, 30*n+1)}
    rows = []
    pivots = {}
    weights = {}
    for edge_id, (u, v, copies) in enumerate(edges):
        full = copies * (DEGREE//small)
        if mode == "near" and edge_id == 0:
            # The exceptional frame and its mate each occur exactly once at full degree.
            quotient, remainder = divmod(full//2-1, copies//2-1)
            amounts = [1] + [quotient+int(j < remainder) for j in range(copies//2-1)]
        else:
            amounts = [DEGREE//small]*(copies//2)
        assert 2*sum(amounts) == full
        for group, replicas in enumerate(amounts):
            damaged = edge_id == 0 and (mode == "frustrated" or group == 0)
            choices = [rng.randrange(2) for _ in range(30)]
            for mate in range(2):
                index = len(pivots)
                p = 30*n + index + 1
                planted[p] = 0
                weights[p] = replicas
                pairs = [tuple(sorted((1+30*u+j, 1+30*v+j))) for j in range(30)]
                pivots[p] = tuple(pairs[:2])
                sides = [list(range(0, 30, 2)), list(range(1, 30, 2))]
                for side, slot in zip(sides, divmod(index % 225, 15)):
                    side[0], side[slot] = side[slot], side[0]
                for j in sides[0] + sides[1]:
                    i, h = pairs[j]
                    negative = j % 2
                    left = choices[j] ^ (mate and j == 0)
                    right = left ^ negative ^ int(not (j == 1 and damaged))
                    rows.append((-p if negative else p, -i if left ^ planted[i] else i,
                                 -h if right ^ planted[h] else h))
    assert row_marks(rows, compiled=True, designation=set(pivots)) == pivots
    assert not literal_score(rows, planted)
    return rows, pivots, weights


def recover_and_run(printed, labels, weights, rng, limit):
    raw, decorated, mapping = recover_printed_junctions(printed)
    inverse = {abs(name): v for v, name in mapping.items()}
    named = rename_marks(labels, inverse)
    checks = MarkedComparisons(raw, named, set(named))
    multiplicity = {inverse[p]: count for p, count in weights.items()}
    votes = defaultdict(Counter)
    for p, (a, b) in checks.probes.items():
        votes[a][b] += multiplicity[p]
    assert linear_solve(checks.ordered) is None
    bath = AffineMarkBath(len(checks.sampler.names), {a: (v[0], v[1]) for a, v in votes.items()})
    total = sum(weights.values())
    x = rng.getrandbits(bath.n)
    initial = bath.failures(x)
    for step in range(1, limit+1):
        draw = bath.step(x, rng)
        x = draw.word
        failed = bath.failures(x)
        if 100000*failed > 30967*total:
            continue
        exterior = {name: (x >> j) & 1 for j, name in enumerate(checks.sampler.names)}
        # Score the sampled raw orientation itself.
        candidate = optimal_word(checks.sampler.rows, exterior)
        cost = sum(multiplicity[abs(row[0])] for row in checks.sampler.rows
                   if all(candidate[abs(v)] == (v < 0) for v in row))
        if 32*cost < 3*30*total:
            ordinary = literal_score(raw, candidate)
            word = _physical_word(printed, raw, decorated, mapping, candidate, ordinary)
            assert set(word) == {abs(v) for row in printed for v in row}
            return word, ordinary, (step, initial, failed, cost, draw.retained_rank, draw.fresh_rank)
    raise AssertionError(f"{limit} sweeps missed the joint mark and native threshold")


def literal_prints():
    results = []
    for mode in ("near", "frustrated"):
        rows, marks, weights = printed_templates(mode)
        for decorated in (False, True):
            rng = Random(914 + int(decorated) + 2*(mode == "near"))
            _, _, blocks = print_native(rows, decorated)
            old = tuple(clause for block in blocks for clause in block)
            printed, names = transformed(old, rng)
            labels = rename_marks(marks, names)
            physical_weights = {abs(names[p]): count for p, count in weights.items()}
            plain, score, _, trace = native_heat_bath_word(printed, labels, 2, Random(14071))
            assert literal_score(printed, plain) == score and len(trace) == 2
            del plain
            for full_degree in (False, True):
                counts = physical_weights if full_degree else dict.fromkeys(physical_weights, 1)
                word, ordinary, trace = recover_and_run(printed, labels, counts, rng,
                                                        60 if full_degree else 1024)
                assert literal_score(printed, word) == ordinary
                canonical = {name: word[abs(image)] ^ (image < 0) for name, image in names.items()}
                weighted = sum(literal_score(block, canonical) * counts[abs(names[abs(row[0])])]
                               for block, row in zip(blocks, rows))
                assert weighted == trace[3]
                size = 30 * len(blocks[0]) * sum(counts.values())
                results.append((mode, decorated, size, ordinary, trace))
    return results


if __name__ == "__main__":
    print("Fair and worst bounds; signed conditional native means", checked_margins(), flush=True)
    print("Coupled torus ranks, populations and actual-temperature steps", large_graph_traces(), flush=True)
    print("Native clauses, literal loss, first passage, marks, weighted native loss and ranks", literal_prints())
