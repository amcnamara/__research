"""Check successive unary/pair closures and one-pivot reconstruction on hidden named clauses."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_native_zero_loss_moments_on_regular_sat_lifts import finite_moments, padded_petersen, sliding_pairs
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from choosing_pivot_polarities_before_exterior_pairs import odd_literal_word
from conditional_implication_moments import solve_gf2
from conditioning_one_pivot_in_signed_pair_windows import PairWindows, native_word
from shared_quantum_phases import homogeneous_kernel


def representation_table(rows, signs):
    boundaries = [0]
    phases = [0]
    for row, sign in zip(rows, signs):
        boundaries += [x ^ row for x in boundaries]
        phases += [x ^ sign for x in phases]
    return boundaries, phases


def add_relations(rows, relations, pins, known, *, unary):
    used = 0
    for outside, representative in relations:
        added = representative & ~used
        if not added:
            continue
        k = added.bit_count()
        sites = 0
        for j, mask in enumerate(rows):
            if (added >> j) & 1:
                sites |= mask
        fresh = (sites & ~known).bit_count()
        assert 3 * fresh <= 5 * k, (unary, outside, representative, added, fresh)
        used |= added
        known |= sites
    return used, known


def forest_closures():
    # A row tree with branching and a disconnected limb exercises components and fixed sites.
    rows = [sum(1 << i for i in triple) for triple in (
        (0, 1, 2), (0, 3, 4), (0, 5, 6), (3, 7, 8), (4, 9, 10), (7, 11, 12),
        (7, 13, 14), (10, 15, 16), (15, 17, 18), (19, 20, 21), (20, 22, 23), (21, 24, 25))]
    rng = Random(8513)
    signs = [rng.randrange(2) for _ in rows]
    boundaries, phases = representation_table(rows, signs)
    assert len(set(boundaries)) == 1 << len(rows)
    # Directly verify the vertex expansion needed by the two closures on every row set.
    vertex_sets = [0]
    for scope in rows:
        vertex_sets += [v | scope for v in vertex_sets]
    assert all(4 * v.bit_count() > 7 * sel.bit_count() for sel, v in enumerate(vertex_sets) if sel)
    tests = Counter()
    for pins in [(0,), (1, 2), (0, 3, 4), (1, 2, 7, 20)] + [
            tuple(sorted(rng.sample(range(26), rng.randint(1, 5)))) for _ in range(80)]:
        pin_mask = sum(1 << v for v in pins)
        shortest = {}
        for sel, boundary in enumerate(boundaries):
            outside = boundary & ~pin_mask
            if 1 <= outside.bit_count() <= 2:
                if outside not in shortest or sel.bit_count() < shortest[outside].bit_count():
                    shortest[outside] = sel
        unary = [(out, rep) for out, rep in shortest.items() if out.bit_count() == 1]
        fixed = pin_mask | sum(out for out, _ in unary)
        rng.shuffle(unary)
        f1, sites1 = add_relations(rows, unary, pins, pin_mask, unary=True)
        assert fixed & ~sites1 == 0 and f1.bit_count() <= 12 * len(pins)
        seed = pin_mask
        for row in rows:
            if row & fixed:
                seed |= row
        pairs = [(out, rep) for out, rep in shortest.items() if out.bit_count() == 2]
        rng.shuffle(pairs)
        f2, sites2 = add_relations(rows, pairs, pins, seed, unary=False)
        assert all(out & ~sites2 == 0 for out, _ in pairs)
        assert f2.bit_count() <= 12 * seed.bit_count()
        kernel = homogeneous_kernel(26, rows + [1 << v for v in pins])
        signatures = [sum(((w >> i) & 1) << j for j, w in enumerate(kernel)) for i in range(26)]
        for i in range(26):
            assert (signatures[i] == 0) == bool(fixed & (1 << i))
            for j in range(i):
                outside = ((1 << i) | (1 << j)) & ~pin_mask
                assert (signatures[i] == signatures[j]) == (not outside or outside in shortest)
                tests["pair statuses"] += 1
        for values in product(range(2), repeat=len(pins)):
            packed = solve_gf2(list(zip(rows, signs)) + [(1 << v, x) for v, x in zip(pins, values)])
            if packed is None:
                continue
            tests["positive pin words"] += 1
            for outside, rep in shortest.items():
                expected = phases[rep] ^ ((packed & boundaries[rep] & pin_mask).bit_count() % 2)
                assert ((packed & outside).bit_count() % 2) == expected
                tests["conditional signs"] += 1
        tests["pin sets"] += 1
    return dict(tests)


def one_pin_in_microscopic_moments():
    model, table = finite_moments(padded_petersen())
    examples = [1, 11, 14, 17]
    comparisons = 0
    counts = []
    for name in examples:
        expected = len(model.incident[name])
        for sign in (-1, 1):
            nonzero = 0
            pin = model.bit[name]
            for a, b in combinations(model.names, 2):
                mask = model.bit[a] ^ model.bit[b]
                value = table.get(mask, 0) + sign * table.get(mask ^ pin, 0)
                nonzero += int(value != 0)
                assert value in (-1, 0, 1)
                comparisons += 1
            assert nonzero == expected
        counts.append(expected)
    return comparisons, counts


def twins(size):
    clean = sliding_pairs(size)
    result = list(clean)
    for p, a, b in clean:
        pivot = abs(p) + 2 * size
        if (abs(p) - 2 * size - 1) // 2 == ((abs(a) - 1) // 2 - 29) % size:
            b = -b
        result.append((pivot if p > 0 else -pivot, a, b))
    return result


def named_conditionals():
    rng = Random(11191)
    results = []
    for n in (31, 47):
        original = twins(n)
        assert odd_literal_word(original) is None
        hidden, _ = transformed(original, rng)
        model = PairWindows(hidden)
        assert model.exceptions == 2*n == len(original) // 60
        score, word = model.construct()
        assert score == literal_score(hidden, word) == 0
        chosen = rng.choice(list(model.pivots))
        scores = [[], []]
        for value in (0, 1):
            for _ in range(64):
                bits = {pair: rng.randrange(2) for pair in model.by_pair}
                word = model.conditioned(chosen, value, bits)
                assert word[chosen] == value
                scores[value].append(literal_score(hidden, word))
        assert min(map(max, scores)) == 0 and max(map(max, scores)) <= model.exceptions
        assert max(map(max, scores)) > 0
        physical = []
        for decorated in (False, True):
            _, _, groups = print_native(original, decorated)
            received, _ = transformed([r for block in groups for r in block], rng)
            word, cost, errors = native_word(received)
            assert cost == literal_score(received, word) == 0
            assert errors == 2*n
            physical.append(len(received))
        results.append((n, model.exceptions, sorted(map(max, scores)), physical))
    return results


def size_checks():
    for k in range(1, 513):
        singleton = 1 if k == 1 else (3*k + 1) // 2
        pair = (3*k + 2) // 2 - int(k in (1, 2, 4))
        assert max(singleton, pair) <= F(5*k, 3)
    d = 3571320
    delta = F(1, (100*d)**64)
    assert F(1344*d, 2048*30) * delta < F(1, 20000)
    return 512


if __name__ == "__main__":
    print("Extension inequalities and tail slack", size_checks())
    print("Exhaustive affine pin tables and two-stage closure", forest_closures())
    print("Conditioned signed pseudo-Gram entries and affected pairs", one_pin_in_microscopic_moments())
    print("Hidden pair-window parity distances, conditional maxima and native scores", named_conditionals())
