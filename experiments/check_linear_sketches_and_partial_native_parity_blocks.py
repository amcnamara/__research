"""Check every sketch syndrome, selected physical blocks, and equal-rank coordinate disclosure."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from honest_parity_restrictions_for_clause_search import (
    add, failure_polynomial, interpolation_nodes, multiply, phase_query_outputs, sample_partial_solution,
    small_representations,
)
from linear_sketches_and_partial_native_parity_blocks import (
    averaged_character, block_equations, character_basis, implied_character, partial_character,
    repeated_simplex, selected_block_layout,
)
from zero_loss_moments_on_the_printed_five_row_source import signed_blocks


def incidence_control():
    edges = [(i, 8+j) for i in range(8) for j in range(8) if (i-j) % 8 in (0, 1, 3)]
    scopes = [tuple(j+1 for j, e in enumerate(edges) if v in e) for v in range(16)]
    rows = [sum(1 << (j-1) for j in scope) for scope in scopes]
    phases = [-1]+[1]*15
    return rows, phases, signed_blocks(scopes, phases)


def word_passes(row, word):
    return any((word >> (abs(l)-1) & 1) == int(l > 0) for l in row)


def combinations_of_rows(rows):
    span = [0]
    for row in rows:
        span += [v ^ row for v in span]
    return span


def one_layout(mode, rows, signs, source, stats):
    rng = Random(80186)
    total, n = len(rows), 24
    homes = [j//4 for j in range(len(source))]
    if mode == "raw":
        signals = [(None, 1 << i, 0, 1) for i in range(n)]
        physical, row_homes = source, homes
        equations = [([a], [b]) for a, b in zip(rows, signs)]
        limit, sketch, per_group = 5, [(1 << n)-1], 3
    else:
        decorated = mode == "decorated"
        _, signals, blocks = selected_block_layout(source, homes, decorated)
        physical = [clause for block in blocks for clause in block]
        row_homes = [home for home, block in zip(homes, blocks) for _ in block]
        equations = [block_equations(i, rows, signs, signals, n) for i in range(total)]
        limit, sketch = 7, repeated_simplex(len(signals), 3)
        per_group = 3+4*(13 if decorated else 10)
    m = len(signals)
    raw_coords = [(1 << i, 1) for i in range(m)]
    failures = [failure_polynomial(c, raw_coords) for c in physical]
    distance = min(v.bit_count() for v in combinations_of_rows(sketch)[1:])
    assert distance > 1+per_group*limit+5
    representations = small_representations(rows, signs, limit)
    assert max(len(family) for support, (family, _) in representations.items() if support.bit_count() <= 5) == 3
    queries = []
    masks = set()
    for _ in range(20):
        sites = rng.sample(range(m), 4)
        outputs = phase_query_outputs(sites, raw_coords)
        labels = rng.sample(range(len(physical)), 4)
        correct = [multiply(p, failures[j]) for p, j in zip(outputs, labels)]
        error = {0: 1}
        for part in correct:
            masks.update(part)
            error = add(error, part, -1)
        queries.append((labels, correct, error))
    masks.update(1 << j for j in range(m))
    terms = {mask: partial_character(mask, signals, representations, limit) for mask in masks}
    for mask, term in terms.items():
        assert mask.bit_count() <= 5
        if term:
            assert len(term[0]) <= (3 if mode == "raw" else 6)
    for level in range(limit+1):
        for _ in range(7):
            selected = set(rng.sample(range(total), level))
            where = [j for i in selected for j in equations[i][0]]
            phases = [s for i in selected for s in equations[i][1]]
            # Bit zero is the fixed sign. Every remaining label bit is an independent syndrome input.
            basis = character_basis(where+sketch, [int(s < 0) for s in phases]+[
                1 << (j+1) for j in range(len(sketch))])
            tested = rng.sample(sorted(masks), min(len(masks), 144))
            for mask in tested:
                term = terms[mask]
                expect = term[1] if term is not None and term[0] <= selected else 0
                label = implied_character(mask, basis)
                for beta in range(1 << len(sketch)):
                    actual = 0 if label is None else 1-2*((label & (1+2*beta)).bit_count() & 1)
                    assert actual == expect
                    stats["conditional characters on individual syndromes"] += 1
            if mode != "raw":
                assert implied_character(1 << n, basis) is None
                free_private = [j for j in range(n+1, m) if signals[j][0] not in selected]
                for j in rng.sample(free_private, min(len(free_private), 10)):
                    assert implied_character(1 << j, basis) is None
                    stats["unfixed private coordinates with fair marginal"] += 1
            for beta in range(1 << len(sketch)):
                rhs = phases+[1-2*(beta >> j & 1) for j in range(len(sketch))]
                word = sample_partial_solution(m, where+sketch, rhs, range(len(rhs)), rng)
                assert all((a & word).bit_count() % 2 == int(s < 0) for a, s in zip(where+sketch, rhs))
                for c, home in zip(physical, row_homes):
                    if home in selected:
                        assert word_passes(c, word)
                        stats["actually satisfied selected numbered or source rows"] += 1
                stats["complete honest assignments at a fixed syndrome"] += 1
    degree_limit = 3 if mode == "raw" else 6
    nodes, weights = interpolation_nodes(total, limit, degree_limit)
    for labels, correct, error in queries:
        for part, j in zip(correct, labels):
            home = row_homes[j]
            for level in range(limit+1):
                full_mean = sum(c*averaged_character(terms[k], level, total) for k, c in part.items())
                omitted = sum(c*averaged_character(terms[k], level, total, home) for k, c in part.items())
                assert full_mean == (1-Fraction(level, total))*omitted
                stats["home-exclusion laws with free private sites"] += 1
        values = [sum(c*averaged_character(terms[k], level, total) for k, c in error.items()) for level in nodes]
        assert all(0 <= value <= 1 for value in values)
        assert sum(v*w for v, w in zip(values, weights)) == 1
        stats["extrapolations on fixed sketch syndromes"] += 1 << len(sketch)


def coordinate_comparison():
    rng = Random(16027)
    stats = Counter()
    n = 20
    source = [tuple(s*(1+(i+j) % n) for j, s in enumerate(signs)) for i in range(n)
              for signs in product((-1, 1), repeat=3)]
    for mode in ("raw", "bare", "decorated"):
        if mode == "raw":
            N, physical, candidate = n, source, source[:8]
        else:
            _, N, blocks = print_native(source, mode == "decorated")
            physical = [c for block in blocks for c in block]
            candidate = [c for block in blocks[:8] for c in block]
        known = {abs(l) for c in candidate for l in c}
        rank = len(known)
        assert 4*rank <= N
        sketch = [sum(1 << (4*j+k) for k in range(4)) for j in range(rank)]
        basis = character_basis(sketch, [1 << (i+1) for i in range(rank)])
        checked = set()
        for clause in physical:
            sites = [1 << (abs(l)-1) for l in clause]
            checked.update(combinations_of_rows(sites)[1:])
        assert all(implied_character(s, basis) is None for s in checked)
        stats["three-site marginal identities valid at every syndrome"] += len(checked)
        for _ in range(64):
            word = rng.getrandbits(N)
            visible = word & sum(1 << (j-1) for j in known)
            found = next(c for c in candidate if not word_passes(c, visible))
            assert not word_passes(found, word)
            stats["failed-row choices with zero supplementary reads"] += 1
    return stats


if __name__ == "__main__":
    rows, phases, source = incidence_control()
    for mode in ("raw", "bare", "decorated"):
        result = Counter()
        one_layout(mode, rows, phases, source, result)
        print(mode, ", ".join(f"{count:,} {name}" for name, count in result.items()), flush=True)
    result = coordinate_comparison()
    print(", ".join(f"{count:,} {name}" for name, count in result.items()), flush=True)
