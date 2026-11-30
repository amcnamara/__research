"""Read the two schedules from signed clauses, reconstruct every scope choice, and score it."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from adaptive_matching_conflicts_at_forced_sat_nominations import calibrated_orders, face_unit_word, forced_parent
from check_anonymous_parent_and_matched_words_on_consistency_rings import disguise
from check_imperfect_native_words_from_recovered_qhorn_charts import physical
from check_original_sat_bits_in_repeated_bank_signatures import native_samples, repeated_tables, torus
from check_qubit_thresholds_for_classical_sat_rounding import hidden_scores
from check_signed_ring_loss_on_two_scope_sat_reductions import loss, scopes
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from identifying_left_queries_from_opposite_folded_banks import ObservedBanks
from independent_separating_parities_for_two_scope_sat import read_scopes
from projected_clause_labels_on_the_compact_sat_source import gain_coefficients, power_enclosure, tuple_price_enclosure
from reading_variable_consistency_rings_from_signed_sat_clauses import minority_pin, read_ring
from recovering_original_clauses_from_repeated_query_evaluations import recover_original
from selecting_two_matchings_from_the_signed_sat_ring import acquire_parent, choose_by_scope
from two_preselected_sat_ring_matchings_against_hidden_heads import (
    acquire_binary_pair, labels_from_short_word, partition_parent, shortened_parent, sign_against_pairs,
    three_fixed_matchings,
)


def check_choices(rows, pair, switches, labels):
    totals, holes, ends = read_scopes(Counter(rows))
    for s, weight in totals.items():
        h = labels[s]
        assert h not in holes[s]
        choices = [next(iter(m.intersection(s))) for m in pair]
        assert all(len(m.intersection(s)) == 1 for m in pair)
        if weight == 3:
            v = choices[int(s in switches)]
            assert h >> s.index(v) & 1 == minority_pin(holes[s], s.index(v))
    values = {v: {labels[s] >> s.index(v) & 1 for s in near} for v, near in ends.items()}
    return {v for v in values if len(values[v]) > 1}, {v: min(bits) for v, bits in values.items()}


def native_from_selected(rows, labels, switches, *, score=hidden_scores, draw_seed=None):
    rules = scopes(rows)
    rules.sort(key=lambda item: (tuple(v+1 for v in item[0]) not in switches, item[0]))
    if draw_seed is not None:
        Random(draw_seed).shuffle(rules)
    word = {}
    for s, h in labels.items():
        for k, v in enumerate(s):
            assert word.setdefault(v, h >> k & 1) == h >> k & 1
    assert not loss(rows, word)
    n = len(word)
    named = {j*n+v-1: bit for v, bit in word.items() for j in range(2)}
    return native_samples(rules, named, n, 16, 896, score=score, draw_seed=draw_seed)


def hard(blocks):
    old = forced_parent(blocks)
    orders = calibrated_orders(old, blocks)
    results = []
    rng = Random(12578+blocks)
    mixed = {abs(v): rng.choice((-1, 1)) for r in old for v in r}
    for label, signs in (("original", dict.fromkeys(mixed, 1)), ("complement", dict.fromkeys(mixed, -1)),
                         ("site gauges before printing", mixed)):
        raw = encode([tuple(signs[abs(v)]*v for v in row) for row in old], occurrence_orders=orders)
        received, _ = disguise(raw.rows, 915687+blocks)
        counts = Counter(received)
        layer = read_ring(counts)
        X = acquire_parent(layer.old)
        assert not loss(layer.old, X)
        limits = tuple(dict.fromkeys((0, 1, blocks//2, None))) if blocks <= 9 and label == "original" else (None,)
        budget_prices = []
        for cap in limits:
            policy = choose_by_scope(counts, cap)
            disagree, _ = check_choices(received, policy.schedules, policy.switched, policy.labels)
            r = len(policy.switched)
            assert r + len(disagree) == policy.sole_breaks
            if label == "original":
                assert r == (blocks if cap is None else min(cap, blocks)) and policy.sole_breaks == blocks
            if label == "complement":
                assert policy.sole_breaks == 0
            short, units = shortened_parent(layer, policy.schedules)
            assert not loss(short+[(v,) for v in units], X)
            actual = None
            if blocks == 3 and cap is None:
                actual = native_from_selected(received, policy.labels, policy.switched)
            if blocks == 3 and cap == 1:
                choice = {tuple(v-1 for v in s): h for s, h in policy.labels.items()}
                actual = physical(scopes(received), [choice]*2, 16, 896, 3, target=min(disagree)-1)
            budget_prices.append((r, len(disagree), actual))
        results.append((label, budget_prices))
    return blocks, results


def fresh_supports():
    # Three signed tokens appear with different slot multiplicities on the two sides.
    pool = tuple((a, a+3, a % 2) for a in range(1, 5))
    rng = Random(5196)
    seen = 0
    for k in range(30):
        bag = {}
        for _ in range(4):
            a = tuple(sorted(rng.choices(pool, k=5)))
            b = tuple(sorted(rng.choices(pool, k=5)))
            bag[a, b] = rng.randrange(1, 19)
        for q in (1, 2):
            model = ObservedBanks(bag)
            blind = model.identify_supports(q)
            # Some artificial exchangeable bags have negative conditional variance.
            # Compute just the nonzero conditional probabilities directly on this finite support.
            anchors = {(i, j) for left, right, _ in model.stars for i in combinations(sorted(left.elements()), q)
                       for j in combinations(sorted(right.elements()), q)}
            support = {tuple(frozenset(arm) for arm in model.condition(*a)[1]) for a in anchors}
            minimal = {pair for pair in support if not any(a <= pair[0] and b <= pair[1] and (a, b) != pair
                                                          for a, b in support)}
            assert blind.keys() == minimal == ObservedBanks(dict.fromkeys(bag, 1)).identify_supports(q).keys()
            seen += len(anchors)
    return seen


def complete_product():
    raw = encode([(-1, -2, -3), (-1, 2, 3)])
    rules = scopes(raw.rows)
    _, relations, union, _, _ = repeated_tables(rules)
    original = recover_original(relations, union)
    counts = Counter(original.clauses)
    policy = choose_by_scope(counts)
    labels = policy.product_choices(original, relations)
    assert len(original.original_word(labels)) == 48 and len(labels) == 256
    assert len(counts) == 80 and sum(map(len, union)) == 16384
    return len(counts), len(labels), sum(map(len, union))


def fixed_menu(side, test_native=False):
    k = side**2
    initial = encode(partition_parent(side, [(0, 0)]*k))
    fixed = three_fixed_matchings(Counter(initial.rows))
    menu = list(combinations(fixed, 2))
    states, conflicts, value = sign_against_pairs(k, menu)
    raw = encode(partition_parent(side, states))
    counts = Counter(raw.rows)
    layer = read_ring(counts)
    X = acquire_parent(layer.old)
    assert not loss(layer.old, X)
    assert all(tuple(map(abs, a)) == tuple(map(abs, b)) for a, b in zip(initial.rows, raw.rows, strict=True))
    if value**15 < Fraction(3, 4)**(4*k):
        assert 15*min(conflicts) > 4*k
    measured = []
    for pair, c in zip(menu, conflicts, strict=True):
        labels, switches, d = labels_from_short_word(layer, counts, pair, X)
        disagree, _ = check_choices(raw.rows, pair, switches, labels)
        assert d == len(disagree) >= c
        measured.append(d)
    # Any legal corner at any high of a ring has at least one of these three edges favored.
    totals, holes, _ = read_scopes(counts)
    for s in totals:
        pins = {next(iter(matching.intersection(s))) for matching in fixed}
        assert pins == set(s)
        if totals[s] == 3:
            for h in set(range(8))-holes[s]:
                assert any(h >> j & 1 == minority_pin(holes[s], j) for j in range(3))
    p = choose_by_scope(counts)
    assert not check_choices(raw.rows, p.schedules, p.switched, p.labels)[0]
    native = native_from_selected(raw.rows, p.labels, p.switched) if test_native else None
    return k, conflicts, measured, p.sole_breaks, native


def grid_binary(side):
    raw_rows = [tuple(v+1 for v in variables) for variables, _ in torus(side)]
    first = encode(raw_rows)
    rng = Random(16879+side)
    scaffold, spelling = disguise(first.rows, 1878+side)
    pair = three_fixed_matchings(Counter(scaffold))[:2]
    offered = pair[0] | pair[1]
    plant = {v: rng.randrange(2) for v in first.rings}
    program = []
    for j, row in enumerate(raw_rows):
        new = []
        for k, v in enumerate(row):
            x, y, z, _ = first.sites(3*j+k)
            if abs(spelling[z]) not in offered:
                positive = bool(plant[v])
            else:
                positive = abs(spelling[y]) not in offered
            new.append(v if positive else -v)
        program.append(tuple(new))
    final, spelling_again = disguise(encode(program).rows, 1878+side)
    assert spelling == spelling_again
    layer = read_ring(Counter(final))
    assert all(len({abs(a) for a in row}) == 3 for row in layer.old)
    assert loss(layer.old, dict.fromkeys(range(1, 3*side**2+1), 0))
    assert loss(layer.old, dict.fromkeys(range(1, 3*side**2+1), 1))
    try:
        face_unit_word(layer.old)
    except ValueError:
        pass
    else:
        raise AssertionError("the mixed grid unexpectedly reduced to forced faces and independent clauses")
    selected, labels, switches = acquire_binary_pair(Counter(final))
    short, units = shortened_parent(layer, selected)
    assert max(map(len, short)) <= 2 and not units
    assert not check_choices(final, selected, switches, labels)[0]
    actual = native_from_selected(final, labels, switches) if side == 5 else None
    return len(plant), len(layer.old), len(final), Counter(map(len, short)), len(switches), actual


def prices():
    ratio = Fraction(11, 12)**15*Fraction(4, 3)**4
    assert 2**15*ratio**80 < 1
    gap = Fraction(4, 5625)
    h, gains = gain_coefficients()
    floors = [h-gains[0]*power_enclosure(base, u, 90)[1]-Fraction(32, 1 << 25)
              for base, u in ((1-gap, 10000), (1-gap**2/8, 120000000))]
    assert floors[0] > Fraction(937765, 10**7) and floors[1] > Fraction(9382408, 10**8)
    actual = []
    for switched in (8, 9):
        d = 30-switched
        lo, hi = tuple_price_enclosure((15000-d, 0, d), 10000, 55)
        actual.append((switched, float(lo), float(hi)))
        if switched == 8:
            assert lo-Fraction(32, 1 << 25) > Fraction(3, 32)
        else:
            assert hi+Fraction(32, 1 << 25) < Fraction(3, 32)
    return [float(v) for v in floors], actual


if __name__ == "__main__":
    print("Support-only anchor comparisons and complete hidden two-copy product", fresh_supports(), complete_product(),
          flush=True)
    print("Received hard and sign-reversed rings, signed old gauges, switches and true native scores",
          [hard(k) for k in (3, 9, 30)], flush=True)
    print("Preselected pairs, locally acquired pair and original native rate",
          [fixed_menu(s, s == 5) for s in (5, 15)], prices(), flush=True)
    print("Proper linear mixed-sign torus outside the parent face constructor", [grid_binary(s) for s in (5, 11)])
