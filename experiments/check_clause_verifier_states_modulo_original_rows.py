"""Check provisional clause scans, full physical inputs, masked arbitrary gates and PC certificates."""

from collections import Counter
from itertools import permutations, product

from check_sat_loss_at_five_row_junctions import print_native
from clause_verifier_states_modulo_original_rows import (
    all_pass_images, clause_flags, gated_old_inputs, local_multipliers, print_verifier, provisional_verifier,
)
from composed_degree_of_shared_boolean_gates import (
    add, compose, defining_rows, evaluate_gates, multiply, native_images, raw_names, row_failure,
    truth_coefficients, value,
)
from hard_restrictions_on_native_conjunction_chains import signal_support
from row_addressed_permutations_and_toggle_cancellation import apply_layer


def degree(poly):
    return max((m.bit_count() for m in poly), default=0)


def check_projected_scan(old, checks, prime, stats, category):
    printed, addresses, layers = print_verifier(len(old), checks)
    images = provisional_verifier(old, checks, prime)
    assert all(not row_failure(images, unit, prime) for unit in printed[:3])
    for i, check in enumerate(checks):
        target = row_failure(old, check, prime)
        rows = printed[3+54*i:3+54*(i+1)]
        assert len(rows) == 54
        failures = [row_failure(images, row, prime) for row in rows]
        assert all(not f for f in failures[:36])
        assert [f for f in failures if f] == ([target, target] if target else [])
        stats[category] += len(rows)
        stats["nonzero copies of original failures"] += sum(bool(f) for f in failures)
    return images, addresses, layers


def one_clause_scans():
    stats = Counter()
    for perm, signs, prime in product(permutations((1, 2, 3)), product((-1, 1), repeat=3), (2, 3, 5, 7)):
        clause = tuple(i*s for i, s in zip(perm, signs))
        old = raw_names(3)
        images, ids, layers = check_projected_scan(old, [clause], prime, stats, "signed proper-clause row products")
        assert max(map(degree, images)) <= 2
        true_root = 0
        printed, _, _ = print_verifier(3, [clause])
        for x in range(8):
            state = true_root
            before = [x >> j & 1 for j in range(3)] + [1, 0, 0]
            for i, (_, layer) in enumerate(layers):
                state = apply_layer(layer, x)[state]
                for code in range(8):
                    trial = before+[code >> j & 1 for j in range(3)]
                    good = all(any(trial[abs(l)-1] == int(l > 0) for l in row)
                               for row in printed[3+18*i:3+18*(i+1)])
                    assert good == (code == 1 << state)
                    stats["literal next-state assignments"] += 1
                before.extend(int(j == state) for j in range(3))
            assert state == (2 if value(row_failure(old, clause, prime), x, prime) else 0)
            assert value(images[ids[-1][0]], x, prime) == 1
    return stats


def physical_scans():
    stats = Counter()
    source = [(1, -2, 3), (-3, 4, -5), (5, -6, 1)]
    for decorated, prime in product(range(2), (2, 3, 5)):
        _, count, blocks = print_native(source, decorated)
        printed = [c for block in blocks for c in block]
        scans = (printed, list(reversed(printed))+printed[:4])
        for checks in scans:
            images, _, _ = check_projected_scan(raw_names(count), checks, prime, stats,
                                                "native verifier rows in independent physical variables")
            assert max(map(degree, images)) <= 2
        for anchor in range(2):
            old = native_images(source, decorated, anchor, prime)
            for checks in (source, printed):
                images, _, _ = check_projected_scan(old, checks, prime, stats,
                                                    "native and raw scans on the common physical section")
                assert max(map(degree, images)) <= 4
            for row, block in zip(source, blocks):
                surviving = [row_failure(old, c, prime) for c in block]
                assert [f for f in surviving if f] == [row_failure(raw_names(6), row, prime)]
                stats["actual original rows on the chosen section"] += len(block)
    return stats


def high_prefix_degrees():
    stats = Counter()
    for m in range(1, 5):
        checks = [(3*i+1, -(3*i+2), 3*i+3) for i in range(m)]
        for p in (2, 3, 5):
            for mode in ("raw", "bare", "decorated"):
                if mode == "raw":
                    old, selected = raw_names(3*m), checks
                else:
                    _, count, blocks = print_native(checks, mode == "decorated")
                    old = raw_names(count)
                    selected = [block[(7 if mode == "decorated" else 5)+2] for block in blocks]
                    assert all(abs(l) > 3*m+1 for row in selected for l in row)
                    for anchor in range(2):
                        section = native_images(checks, mode == "decorated", anchor, p)
                        product0 = {0: 1}
                        for raw, block in zip(checks, blocks):
                            chosen = [row_failure(section, c, p) for c in block if row_failure(section, c, p)]
                            assert chosen == [row_failure(raw_names(3*m), raw, p)]
                            product0 = multiply(product0, add({0: 1}, chosen[0], p, -1), p)
                        assert degree(product0) == 3*m
                        stats["linear true prefix degrees on the raw section"] += 1
                success = {0: 1}
                for row in selected:
                    success = multiply(success, add({0: 1}, row_failure(old, row, p), p, -1), p)
                assert degree(success) == 3*m
                projected = provisional_verifier(old, selected, p)
                assert degree(projected[-3]) == 0
                stats["linear degrees on independent old coordinates"] += 1
    return stats


def masked_computation_and_certificates():
    stats = Counter()
    for p in (2, 3, 5, 7):
        n = 9
        raw = raw_names(n)
        clauses = [(1, -2, 3), (2, 3, -4)]
        sites = list(range(3, n))
        for table in range(16):
            inner = [((0, 1), table), ((1, 2), 6), ((6, 7), 8), ((8, 0), 14), ((7, 8), 6)]
            downstream, local = gated_old_inputs(n, len(clauses), 0, sites, inner)
            gates = clause_flags(clauses)+downstream
            truth, _ = compose(raw, gates, p)
            provisional = all_pass_images(raw, clauses, downstream, p)
            assert all(degree(f) == 0 for f in provisional[n:])
            for k, (parents, fn) in enumerate(gates, n):
                failures = [row_failure(provisional, row, p) for row in defining_rows(parents, fn, k)]
                nonzero = [f for f in failures if f]
                assert nonzero == ([row_failure(raw, clauses[k-n], p)] if k-n < len(clauses) else [])
                stats["clause flags and unrestricted downstream definitions"] += len(failures)
            for x in range(1 << n):
                old = [(x >> j) & 1 for j in range(n)]
                word = evaluate_gates(old, gates)
                enabled = int(not word[n])
                direct = evaluate_gates([enabled*old[v] for v in sites], inner)
                assert [word[i] for i in local] == direct
                assert value(truth[local[-1]], x, p) == direct[-1]
                stats["masked raw circuit words"] += 1
        product_circuit = [((0, 1), 8)]
        for j in range(2, len(sites)):
            product_circuit.append(((len(sites)+len(product_circuit)-1, j), 8))
        downstream, local = gated_old_inputs(n, len(clauses), 0, sites, product_circuit)
        truth, _ = compose(raw, clause_flags(clauses)+downstream, p)
        assert degree(truth[local[-1]]) == n
        stats["full-degree guarded products"] += 1

        local_rows = [(1, -2, 3), (-3, 4, 5), (2, -4, 5)]
        site_count = 5
        for seed in range(64):
            vals = []
            for x in range(1 << site_count):
                failed = [i for i, row in enumerate(local_rows)
                          if all((x >> (abs(l)-1) & 1) == int(l < 0) for l in row)]
                vals.append(int(bool(failed) and (x*17+seed*13+sum(failed)) % 7 < 4))
            table = sum(c << x for x, c in enumerate(vals))
            target = {m: c for m, c in enumerate(truth_coefficients(site_count, table, p)) if c}
            multipliers = local_multipliers(site_count, local_rows, target, p)
            rebuilt = {}
            for row, mult in zip(local_rows, multipliers):
                sites0 = sum(1 << (abs(l)-1) for l in row)
                assert not signal_support(mult) & sites0
                rebuilt = add(rebuilt, multiply(row_failure(raw, row, p), mult, p), p)
            assert rebuilt == target
            stats["exact local clause-ideal certificates"] += 1
    return stats


if __name__ == "__main__":
    print("Signed three-state scan and complete row checks", one_clause_scans())
    print("Two full printed verifiers and raw-source scans", physical_scans())
    print("Extensive genuine prefix degree versus provisional constants", high_prefix_degrees())
    print("Masked arbitrary circuits and local axiom derivations", masked_computation_and_certificates())
