"""Check positive root support by direct trees, four-state kernels and literal scores."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random
from unittest.mock import patch

from check_irregular_quaternary_quotients import cubic_expansion
from check_sampling_closed_quaternary_additions import cycle_matching, make_rows
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from root_support_on_mixed_quaternary_additions import (
    DIGITS, SeriesParallelRootLaw, parallel, point, quotient, root_distribution, series,
)
from recovering_quaternary_addition_from_signed_packets import signed_packet
from sampling_closed_quaternary_additions import ClosedQuaternaryLaw, port_sign


def permutation_matrix(frame):
    return tuple(tuple(F(frame[a] == b) for b in DIGITS) for a in DIGITS)


def support(table):
    values = [x for row in table for x in row if x]
    assert all(sum(row) == 1 for row in table)
    assert all(sum(column) == 1 for column in zip(*table))
    return len(values), min(values)


def kernels():
    frames = tuple(permutations(DIGITS))
    controls = Counter()
    examples = set()
    for left, right in product(frames, repeat=2):
        p, q = map(permutation_matrix, (left, right))
        out = parallel(p, q)
        direct = Counter(((a+c) % 4, (left[a]+right[c]) % 4)
                         for a, c in product(DIGITS, repeat=2))
        for a, b in product(DIGITS, repeat=2):
            assert out[a][b] == F(direct[a, b], 4)
        examples.add(out)
        for shift in DIGITS:
            tab = series(p, point(shift), q)
            assert tab == permutation_matrix([right[(-shift-left[x]) % 4] for x in DIGITS])
            controls["series"] += 1
        controls["parallel atoms"] += 16
    rng = Random(99104)
    examples = sorted(examples)
    for _ in range(220):
        p, q = rng.choices(examples, k=2)
        for result in (parallel(p, q), series(p, point(0), q)):
            s, m = support(result)
            for table in (p, q):
                t, v = support(table)
                assert t <= s and (s != t or v <= m)
            assert m >= support(p)[1]*support(q)[1]/4
            controls["support comparisons"] += 2
    return dict(controls)


def conserved_rows(edges, shift):
    registers = tuple((2*e+1, 2*e+2) for e in range(len(edges)))
    rows = []
    last = 2*len(edges)
    for v in sorted({v for edge in edges for v in edge}):
        ports = [e for e, ends in enumerate(edges) if v in ends]
        frames = []
        for j, e in enumerate(ports):
            sign = 1 if v == edges[e][0] else -1
            bias = shift if v == 0 and j == 0 else 0
            frames.append(tuple(port_sign(j)*(sign*x+bias) % 4 for x in DIGITS))
        (_, block), last = signed_packet(registers, ports, frames, last)
        rows.extend(block)
    return tuple(rows)


def signed_inputs():
    rng = Random(82491)
    stats = Counter()
    outcomes = set()
    graphs = [list(combinations(range(4), 2)), cycle_matching(6), cycle_matching(8)]
    for edges in graphs:
        for trial in range(18):
            crossed = {i for i in range(len(edges)) if rng.randrange(4) < trial % 4}
            rows = (make_rows(edges, crossed, rng, general=True) if trial < 16
                    else conserved_rows(edges, trial-16))
            law = ClosedQuaternaryLaw(rows)
            root = law.graph.order[0]
            charges, kernels = quotient(law)
            result = root_distribution(charges, kernels, law.owner[root])
            if result is None:
                stats["irreducible"] += 1
                continue
            tab = law.tables[root]
            hist = Counter()
            for digits in product(DIGITS, repeat=len(law.chords)):
                values = law._finish(zip(law.chords, digits), law.graph.order, law.graph.pivot)
                residue = sum(port_sign(j)*tab.frames[j][values[e]] for j, e in enumerate(tab.ports))
                hist[law.signs[root]*residue % 4] += 1
            assert result == tuple(F(hist[z], 4**len(law.chords)) for z in DIGITS)
            assert law.forest_count() == hist[0]
            outcomes.add(result[0])
            stats["direct tree seeds"] += sum(hist.values())
            if not hist[0]:
                try:
                    SeriesParallelRootLaw(rows)
                except ValueError as exc:
                    assert "infeasible" in str(exc)
                else:
                    raise AssertionError("accepted an empty fiber")
                stats["infeasible"] += 1
                continue
            sampler = SeriesParallelRootLaw(rows, names=law.names+2)
            assert sampler.residual == result
            for _ in range(3):
                assert not loss(literal_masks(rows), sampler.draw(rng))
                stats["named draws"] += 1
            with patch("completing_balanced_physical_witnesses.balanced_full_sampler",
                       side_effect=lambda n, r, k, d, **kw: (n, r, k, d)):
                width, actual, retained, draw = sampler.physical_sampler(3)
                assert width == law.names+2 and actual == rows and retained == 3
                assert not loss(literal_masks(rows), draw(rng))
    assert 0 in outcomes and F(1) in outcomes and stats["named draws"]
    return dict(stats), sorted(outcomes)


def growing_blocks():
    # An articulation chain of triangles, a middle chord in every fourth diamond,
    # and repeated register bundles. Cubic packet expansion realizes every scope.
    rng = Random(78220)
    results = []
    for n in (8, 32):
        edges = []
        for i in range(n):
            u, v, a, b = i, i+1, n+1+2*i, n+2+2*i
            edges.extend([(u, a), (a, v), (u, b), (b, v)])
            if i % 4 == 0:
                edges.append((a, b))
        physical, cross = cubic_expansion(edges)
        rows = make_rows(physical, cross, rng, general=True)
        sampler = SeriesParallelRootLaw(rows)
        assert sum(sampler.residual) == 1 and sampler.residual[0] > 0
        assert not loss(literal_masks(rows), sampler.draw(rng))
        results.append((n, sampler.law.n, len(sampler.law.roots), float(sampler.residual[0])))
    return results


if __name__ == "__main__":
    print("four-state compositions and support bounds", kernels(), flush=True)
    print("signed original tree proposals and positive probabilities", signed_inputs(), flush=True)
    print("growing nested blocks, packets, components and root acceptance", growing_blocks(), flush=True)
