"""Exhaust the shortened formula on a whole ring and score actual unweighted folded mask names."""

from collections import Counter
from itertools import combinations_with_replacement, product
from random import Random

from check_acquired_scopewise_matchings_on_the_signed_sat_ring import check_choices
from check_original_multiplicities_in_anonymous_folded_banks import exposed_banks
from check_qubit_thresholds_for_classical_sat_rounding import hidden_scores
from check_signed_ring_loss_on_two_scope_sat_reductions import loss, scopes
from check_tensor_products_of_small_pauli_line_tests import packed
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from independent_separating_parities_for_two_scope_sat import read_scopes
from public_pauli_labels_on_folded_sat_stars import FoldedStarPrint
from reading_variable_consistency_rings_from_signed_sat_clauses import minority_pin, read_ring
from rounding_named_pauli_clause_measurements import ordinary_loss, symplectic
from selecting_two_matchings_from_the_signed_sat_ring import policy_from_bank_supports
from two_preselected_sat_ring_matchings_against_hidden_heads import labels_from_short_word, shortened_parent


def exhaustive():
    raw = encode([(1, 2, 3), (-1, 2, -3)]).rows
    counts = Counter(raw)
    totals, holes, _ = read_scopes(counts)
    layer = read_ring(counts)
    highs = sorted(s for s, n in totals.items() if n == 3)
    lows = sorted(s for s, n in totals.items() if n == 2)
    schedules = []
    for edges in product(*highs):
        m = set(edges)
        if all(len(m.intersection(s)) == 1 for s in lows):
            schedules.append(m)
    pairs = list(combinations_with_replacement(range(len(schedules)), 2))
    costs = {}
    for i, j in pairs:
        pair = schedules[i], schedules[j]
        rows, units = shortened_parent(layer, pair)
        costs[i, j] = rows, units
    word_count = comparisons = disjoint = 0
    for values in product(range(2), repeat=3):
        X = dict(enumerate(values, 1))
        table = []
        for clause, (filler, excluded) in zip(layer.clauses, layer.fillers, strict=True):
            local = []
            for nom, fill in product(range(1, 7), set(range(8))-excluded):
                w = {v: fill >> k & 1 for k, v in enumerate(filler)}
                for k, a in enumerate(clause):
                    value = X[abs(a.literal)]
                    if nom >> k & 1 and not (value ^ (a.literal < 0)):
                        break
                    w[a.x] = value ^ a.flips[0]
                    w[a.y] = value ^ a.flips[1]
                    w[a.z] = (nom >> k & 1) ^ a.flips[2]
                else:
                    local.append(w)
            table.append(local)
        possible = set()
        for patches in product(*table):
            w = {v: b for patch in patches for v, b in patch.items()}
            assert not loss(raw, w)
            bad = []
            for m in schedules:
                mask = 0
                for k, s in enumerate(highs):
                    v, = m.intersection(s)
                    mask |= int(w[v] != minority_pin(holes[s], s.index(v))) << k
                bad.append(mask)
            possible.update((i, j) for i, j in pairs if not bad[i] & bad[j])
            word_count += 1
        for i, j in pairs:
            equations, units = costs[i, j]
            q = loss(equations, X)
            assert ((i, j) in possible) == (not q and all(X[abs(a)] ^ (a < 0) for a in units))
            comparisons += 1
            if schedules[i].isdisjoint(schedules[j]):
                pair = schedules[i], schedules[j]
                labels, switches, d = labels_from_short_word(layer, counts, pair, X)
                assert not units and d == q == len(check_choices(raw, pair, switches, labels)[0])
                disjoint += 1
    return len(schedules), len(pairs), word_count, comparisons, disjoint


def literal_banks():
    old = encode([(-1, -2, -3), (-1, 2, 3)])
    _, observed, _, _, sizes = exposed_banks(scopes(old.rows))
    supports = set(observed)
    del observed
    raw, policy = policy_from_bank_supports(supports)
    rng = Random(3917591)
    options = {q: [x for x in range(1, 16) if x != q and not symplectic(x, q, 2)] for q in range(1, 16)}
    factors = 896
    printer = FoldedStarPrint(2*factors)
    samples = rng.sample(sorted(supports, key=lambda pair: (len(pair[0]), min(pair[0]), min(pair[1]))), 8)
    for j, pair in enumerate(samples):
        old_pivot = 10**8+j
        q = [rng.randrange(1, 16) for _ in range(factors)]
        indices = rng.sample(range(71), 60)
        rows = []
        critical = [0, 0]
        for side, arm in enumerate(pair):
            for k, (x, y, sign) in enumerate(rng.choices(sorted(arm), k=15)):
                flip = rng.randrange(2)
                left = -x if flip else x
                right = -y if flip ^ sign else y
                critical[side] += not (raw[x] ^ flip or raw[y] ^ flip ^ sign)
                pos = 2*(15*side+k)
                axis = packed([rng.choice(options[v]) for v in q], 2)
                rows.append((side, left, right, indices[pos:pos+2], axis, rng.randrange(2)))
        assert min(critical) == 0
        raw[old_pivot] = int(critical[1] < critical[0])
        printer.star(old_pivot, packed(q, 2), rng.randrange(2), rows)
    fine = printer.lift_word(raw)
    assert not ordinary_loss(printer.clauses, fine)
    native = hidden_scores(printer.clauses, fine, 215681)
    assert all(score == 0 for _, score in native)
    return len(supports), sizes, len(raw)-len(samples), policy.sole_breaks, native


if __name__ == "__main__":
    print("All schedule pairs, complete coherent words, exact shortened tests and disjoint prices",
          exhaustive(), flush=True)
    print("Only unweighted signed unit moves supplied, followed to numbered physical rows", literal_banks())
