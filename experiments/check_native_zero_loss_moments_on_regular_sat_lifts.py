"""Test signed Gram blocks, both native substitutions, and rounding a genuine perfect law."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from choosing_pivot_polarities_before_exterior_pairs import odd_literal_word, printed_trial
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import fair_loss_mass
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from local_parity_moments_on_spaced_regular_lifts import LocalParityMoments
from rounding_exterior_spins_from_one_reference import native_reference_word, reference_word


def padded_petersen():
    graph = nx.petersen_graph()
    pivots = {tuple(sorted((i, i + 5))): 11 + i for i in range(5)}
    edges = [tuple(sorted(e)) for e in graph.edges() if tuple(sorted(e)) not in pivots]
    exterior = {e: i for i, e in enumerate(sorted(edges), 1)}
    rows = []
    for site in range(10):
        p = 11 + site % 5
        a, b = sorted(exterior[e] for e in exterior if site in e)
        if site < 5:
            rows.append((p, -a, -b if site == 0 else b))
        else:
            rows.append((-p, a, b))
    fresh = 16
    for p in pivots.values():
        for _ in range(14):
            rows.extend(((p, -fresh, fresh + 1), (-p, fresh + 2, fresh + 3)))
            fresh += 4
    return rows


def finite_moments(rows):
    model = LocalParityMoments(rows, 2)
    assert odd_literal_word(rows) is None
    assert literal_score(rows, dict.fromkeys(model.names, 0)) == 0
    # Any set of at most four core clauses induces a forest (Petersen girth five).
    # The pendant padding introduces no additional cycle.
    values = {0: 1}
    for scope, sign in zip(model.masks, model.phases):
        assert scope not in values
        values[scope] = sign
    for i, j in combinations(range(len(rows)), 2):
        scope = model.masks[i] ^ model.masks[j]
        if scope.bit_count() <= 4:
            assert scope.bit_count() == 4 and scope not in values
            values[scope] = model.phases[i] * model.phases[j]
    return model, values


def gram_and_entry_checks(model, values):
    bits = tuple(model.bit.values())
    graph = defaultdict(dict)
    for scope, sign in values.items():
        if not scope:
            continue
        sites = [bit for bit in bits if bit & scope]
        for k in (1, 2):
            for piece in combinations(sites, k):
                left = sum(piece)
                right = scope ^ left
                if right.bit_count() <= 2:
                    graph[left][right] = sign
                    graph[right][left] = sign
    seen = set()
    for root in graph:
        if root in seen:
            continue
        gauges = {root: 1}
        gauges.update(graph[root])
        seen.update(gauges)
        for a, sign in gauges.items():
            assert len(graph[a]) + 1 == len(gauges)
            assert all(graph[a].get(b, 0) == sign * val for b, val in gauges.items() if b != a)
    rng = Random(17813)
    targets = rng.sample(sorted(values), 250)
    targets.extend(sum(rng.sample(bits, rng.randint(1, 4))) for _ in range(500))
    for scope in targets:
        sites = [v for v in model.names if model.bit[v] & scope]
        assert model.entry(sites) == values.get(scope, 0)
    size = 1 + len(bits) + len(bits) * (len(bits) - 1) // 2
    return size, sum(map(len, graph.values())) // 2, len(targets)


def atom_is_zero(corner, model, values):
    terms = [(0, 1)]
    for name, bit in corner:
        terms += [(mask ^ model.bit[name], phase * (-1)**bit) for mask, phase in terms]
    for multiplier in (0, *model.bit.values()):
        assert sum(sign * values.get(mask ^ multiplier, 0) for mask, sign in terms) == 0
    return 1 + len(model.names)


def microscopic_substitution(rows, model, values):
    counts = []
    rng = Random(9167)
    all_corners = set()
    for row, sign in zip(rows, model.phases):
        for bits in product(range(2), repeat=3):
            if (-1)**sum(bits) != sign:
                all_corners.add(tuple(sorted(zip(map(abs, row), bits))))
    source_checks = sum(atom_is_zero(corner, model, values) for corner in all_corners)
    for decorated in (False, True):
        anchor, last, blocks = print_native(rows, decorated)
        image = {v: (v, 0) for v in model.names}
        image[anchor] = (0, 0)
        cursor = anchor
        for u, _, w in rows:
            first = (abs(u), int(u < 0))
            final = (abs(w), int(w > 0))
            for place, vertex in enumerate((first, final, (0, 1))):
                image[cursor + 1] = vertex
                image[cursor + 2] = image[cursor + 3] = (0, 1)
                cursor += 3
                if decorated:
                    cursor += 1
                    image[cursor] = ((0, 1), (first[0], first[1] ^ 1), (0, 0))[place]
            cursor += 1
            image[cursor] = (0, 0)
        assert cursor == last
        native, gauge = transformed([r for block in blocks for r in block], rng)
        mapping = {abs(gauge[u]): (v, sign ^ int(gauge[u] < 0)) for u, (v, sign) in image.items()}
        nonzero = 0
        for clause in native:
            facts = {0: 0}
            for literal in clause:
                name, phase = mapping[abs(literal)]
                required = int(literal < 0) ^ phase
                if facts.setdefault(name, required) != required:
                    break
            else:
                del facts[0]
                assert tuple(sorted(facts.items())) in all_corners
                nonzero += 1
        counts.append((len(native), nonzero))
    return source_checks, counts


def sliding_pairs(count):
    rows = []
    for start in range(count):
        for flip in (1, -1):
            pivot = 2 * count + 2 * start + 1 + int(flip < 0)
            for j in range(30):
                a = 2 * ((start + j) % count) + 1
                b = a + 1
                rows.append((pivot, flip * a, -flip * b) if j < 15 else (-pivot, flip * a, flip * b))
    return rows


def true_law():
    rng = Random(790)
    count = 61
    rows = sliding_pairs(count)
    # Distinct nonzero linear characters provide an exact pairwise-independent perfect law.
    # Bit zero is the common difference of the pair at every site.
    characters = [2*(i+1) + b for i in range(count) for b in (0, 1)]
    pairs = list(combinations(range(2*count), 2))
    seeds = range(1 << max(characters).bit_length())
    pair_counts = [Counter() for _ in pairs]
    for seed in seeds:
        ext = {j + 1: (seed & char).bit_count() % 2 for j, char in enumerate(characters)}
        word = ext | dict.fromkeys({abs(p) for p, _, _ in rows}, seed % 2)
        assert literal_score(rows, word) == 0
        for freq, (a, b) in zip(pair_counts, pairs):
            freq[ext[a + 1], ext[b + 1]] += 1
    assert all(len(c) == 4 and set(c.values()) == {len(seeds) // 4} for c in pair_counts)
    totals = []
    for decorated in (False, True):
        _, _, groups = print_native(rows, decorated)
        received, _ = transformed([r for block in groups for r in block], rng)
        word, score = printed_trial(received, use_odd=True)
        assert score == literal_score(received, word) == 0
        totals.append(len(received))
    excess = sum(i * value for i, value in enumerate(fair_loss_mass(15))) / 30 - F(3, 32)
    assert F(153, 10**6) < excess < F(155, 10**6)
    fair_costs = []
    for _ in range(64):
        outside = {a: rng.randrange(2) for a in range(1, 2*count + 1)}
        fair_costs.append(literal_score(rows, optimal_word(rows, outside)))
    cutoff = F(3 * len(rows), 32)
    assert min(fair_costs) < cutoff < max(fair_costs)
    return len(seeds), len(pairs), totals, (min(fair_costs), max(fair_costs)), float(excess)


def measured_rounding():
    rng = Random(60952)
    rows = sliding_pairs(31)
    # An inactive sign exception leaves the planted OR witness and breaks the exact odd system.
    p, a, b = rows[29]
    rows[29] = p, a, -b
    assert odd_literal_word(rows) is None
    sites = list(range(1, 63))
    n = len(rows)
    tests = 0
    for trial in range(9):
        center = {v: rng.randrange(2) for v in sites}
        atoms = [optimal_word(rows, center)]
        for _ in range(4):
            outside = {v: bit ^ int(rng.randrange(10) < trial + 1) for v, bit in center.items()}
            atoms.append(optimal_word(rows, outside))
        weights = [rng.randrange(1, 9) for _ in atoms]
        total = sum(weights)
        expected = F(sum(w * literal_score(rows, atom) for w, atom in zip(weights, atoms)), total)
        for reference in sites[::4]:
            rho = {v: F(sum(w * (-1)**(atom[v] ^ atom[reference]) for w, atom in zip(weights, atoms)), total)
                   for v in sites}
            score, word = reference_word(rows, rho)
            assert score == literal_score(rows, word)
            assert score <= expected + 30 * sum(1 - abs(x) for x in rho.values())
            tests += 1
    # The other fraction of this true law is uniform on all named ordinary bits.
    noise = F(1, 32)
    rho = {v: (1 if v == 1 else 1 - noise) for v in sites}
    assert noise / 8 + sum(1 - x for x in rho.values()) / len(sites) < F(3, 32)
    physical = []
    for decorated in (False, True):
        _, _, groups = print_native(rows, decorated)
        received, gauge = transformed([r for block in groups for r in block], rng)
        measured = {abs(gauge[v]): value * (1 if gauge[v] * gauge[1] > 0 else -1)
                    for v, value in rho.items()}
        word, score = native_reference_word(received, measured)
        assert score == literal_score(received, word) == 0
        physical.append(len(received))
    return tests, n, physical


if __name__ == "__main__":
    clauses = padded_petersen()
    moment, table = finite_moments(clauses)
    print("Contradictory parity core, full Gram size, signed edges and named entry checks",
          len(clauses), gram_and_entry_checks(moment, table))
    print("Localized forbidden-corner tests and both hidden microscopic projections",
          microscopic_substitution(clauses, moment, table))
    print("Perfect law seeds, fair pairs, hidden native scores, fair cost range and mean excess",
          true_law())
    print("Measured rounding inequalities, non-odd rows and hidden native words", measured_rounding())
