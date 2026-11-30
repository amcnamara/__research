"""Read a genuinely imperfect raw word on a hidden repeated projection and score both numbered outputs."""

from collections import Counter, defaultdict
from random import Random

from check_original_sat_bits_in_repeated_bank_signatures import repeated_tables
from check_qubit_thresholds_for_classical_sat_rounding import hidden_scores
from check_tensor_products_of_small_pauli_line_tests import packed
from check_tolerant_qhorn_thresholds_and_raw_witnesses import attached_parities
from inferring_pauli_operators_from_signed_clause_parities import full_literal_parities, verify
from public_pauli_labels_on_folded_sat_stars import FoldedStarPrint
from recovering_original_clauses_from_repeated_query_evaluations import recover_original
from rounding_named_pauli_clause_measurements import ordinary_loss, symplectic
from tolerant_qhorn_charts_for_the_recovered_sat_clauses import grouped, nearest_scope_choices, tolerant_original_word


def read_labels():
    original_rows = attached_parities(3, 1)
    rules = [(tuple(v-1 for v in sites), holes) for sites, holes in grouped(original_rows).items()]
    n, rows, union, _, truth = repeated_tables(rules, dictator_gauge=0)
    original = recover_original(rows, union)
    old, charts = tolerant_original_word(original.clauses)
    assert all(bit == 0 for bit in old.values()) and [c[2] for c in charts] == [4, 4]
    assert sum(not any(old[abs(v)] ^ (v < 0) for v in row) for row in original.clauses) == 2
    chosen = nearest_scope_choices(original, old, rows)
    local = [{}, {}]
    for label, (selection, table) in zip(chosen, truth):
        for i, ((sites, holes), bits) in enumerate(zip(selection, table[label])):
            assert bits not in holes
            assert local[i].setdefault(sites, bits) == bits
    for policy in local:
        assert sum(bits.bit_count()*len(holes) for sites, holes in rules for bits in [policy[sites]]) == 4
    return rules, local, (n, len(rows), sum(map(len, union)), len(original.clauses), charts)


def physical(rules, policies, depth, factors, wanted, *, target=None, score=hidden_scores, comparison=None):
    rng = Random(91651+depth+factors+(wanted or 0))
    legal = defaultdict(list)
    for sites, holes in rules:
        for v in sites:
            legal[v].extend((sites, hole) for hole in holes)
    def at(policy, sites, v):
        return policy[sites] >> sites.index(v) & 1
    if target is None:
        target, = (v for v, choices in legal.items() if len({at(policies[0], s, v) for s, _ in choices}) == 2)
    elif len({at(policies[0], s, target) for s, _ in legal[target]}) != 2:
        raise ValueError("the requested site has no two projected bit values")
    options = {q: [a for a in range(1, 16) if a != q and not symplectic(a, q, 2)] for q in range(1, 16)}
    printer = FoldedStarPrint(2*factors)
    seen_scopes, old, names = set(), {}, {}
    second_word = {}
    zero_sites = [[v for v in legal if all(at(policy, s, v) == 0 for s, _ in legal[v])]
                  for policy in policies] if wanted is not None else []
    counted = 0
    for star in range(8):
        raw_pivot = 10**7+star
        variables = [rng.choice(sorted(legal)) for _ in range(depth)]
        if wanted is not None:
            variables[0] = target
            for i in range(1, depth):
                variables[i] = rng.choice(zero_sites[i % 2])
        q = [rng.randrange(1, 16) for _ in range(factors)]
        indices = rng.sample(range(71), 60)
        critical = [0, 0]
        other_critical = [0,0]
        rows = []
        for k in range(30):
            side = k//15
            specified_false = wanted is not None and k % 15 < wanted
            while True:
                clauses = []
                for i, v in enumerate(variables):
                    candidates = legal[v]
                    if wanted is not None and i == 0:
                        candidates = [(s, h) for s, h in candidates if at(policies[0], s, v) == (side ^ specified_false)]
                    clauses.append(rng.choice(candidates))
                scope = tuple(s for s, _ in clauses)
                if scope not in seen_scopes:
                    seen_scopes.add(scope)
                    break
            u = sum(1 << (3*i+s.index(v)) for i, (v, (s, _)) in enumerate(zip(variables, clauses)))
            label = sum(policies[i % 2][s] << (3*i) for i, (s, _) in enumerate(clauses))
            if comparison is not None:
                other_label = sum(comparison[i % 2][s] << (3*i) for i, (s, _) in enumerate(clauses))
            maximum = sum(max(set(range(8))-{h}) << (3*i) for i, (_, h) in enumerate(clauses))
            common_scope_sign = rng.randrange(2)
            def address(coefficient, constant):
                key = scope, coefficient
                site, gauge = names.setdefault(key, (len(names)+1, rng.randrange(2)))
                old[site] = gauge ^ common_scope_sign ^ ((coefficient & (label ^ maximum)).bit_count() & 1)
                if comparison is not None:
                    second_word[site] = gauge ^ common_scope_sign ^ ((coefficient & (other_label ^ maximum)).bit_count() & 1)
                return site, gauge ^ constant ^ ((coefficient & maximum).bit_count() & 1)
            coefficient = rng.getrandbits(3*depth)
            a, sa = address(coefficient, 0)
            b, sb = address(coefficient ^ u, 1 ^ side)
            flip = old[a] ^ sa if specified_false else rng.randrange(2)
            failed = not (old[a] ^ sa ^ flip or old[b] ^ sb ^ flip)
            if wanted is not None:
                assert failed == specified_false
            critical[side] += failed
            if comparison is not None:
                other_critical[side] += not (second_word[a] ^ sa ^ flip or second_word[b] ^ sb ^ flip)
            axis = packed([rng.choice(options[v]) for v in q], 2)
            rows.append((side, (-1)**(sa ^ flip)*a, (-1)**(sb ^ flip)*b, indices[2*k:2*k+2], axis, rng.randrange(2)))
        old[raw_pivot] = int(critical[1] < critical[0])
        if comparison is not None:
            second_word[raw_pivot] = int(other_critical[1] < other_critical[0])
        counted += min(critical)
        printer.star(raw_pivot, packed(q, 2), rng.randrange(2), rows)
    full = printer.lift_word(old)
    assert ordinary_loss(printer.clauses, full) == counted
    assert verify(printer.clauses, full_literal_parities(printer.clauses), 2*factors, printer.operators)
    native = score(printer.clauses, full, 71521+depth)
    if comparison is not None:
        native = native, score(printer.clauses, printer.lift_word(second_word), 71521+depth)
    if wanted is not None:
        assert counted == 8*wanted and (32*counted < 3*len(printer.clauses)) == (wanted == 2)
    return depth, factors, len(printer.clauses), counted, native


if __name__ == "__main__":
    source, choices, statistics = read_labels()
    print("Anonymous complete two-round labels and an imperfect verified old word", statistics)
    print("Calibrated signed masks on opposite sides of the native cutoff",
          [physical(source, choices, 7, 280, 2), physical(source, choices, 16, 896, 3)])
    print("Independent incident-clause and complement choices", physical(source, choices, 16, 280, None))
