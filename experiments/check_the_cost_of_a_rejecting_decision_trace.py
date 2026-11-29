"""Replay ordinary-resolution links and independently test their universal witness meaning."""

from collections import Counter
from itertools import permutations, product

from check_sat_loss_at_five_row_junctions import print_native
from clause_verifier_states_modulo_original_rows import clause_flags, print_verifier
from composed_degree_of_shared_boolean_gates import defining_rows, evaluate_gates
from decision_trace_and_witness_correctness import (
    InputProof, circuit_rows, exhaustive_decision_circuit, printed_circuit, propagate_gates,
    prove_clause_flags, prove_scanner_pass, recover_source_clause, strict_gap_comparator,
)
from row_addressed_permutations_and_toggle_cancellation import apply_layer


def sign_vector(rows):
    return [int(lit > 0) for row in rows for lit in row]


def passed(row, word):
    return any((word >> (abs(lit)-1) & 1) == int(lit > 0) for lit in row)


def replay(proof, root):
    allowed = proof.inputs
    for i, step in enumerate(proof.steps):
        assert all(parent < i for parent in step.parents)
        if step.rule == "input":
            assert not step.parents and step.clause in allowed
        elif step.rule == "weakening":
            assert proof.steps[step.parents[0]].clause <= step.clause
        else:
            assert step.rule == "resolution"
            a, b = (proof.steps[j].clause for j in step.parents)
            pivot = step.pivot
            assert pivot in a and -pivot in b
            assert step.clause == (a-{pivot}) | (b-{-pivot})
    assert not proof.steps[root].clause
    return len(proof.trace(root))


def source_recovery():
    stats = Counter()
    for mode, order, signs in product((False, True), permutations((1, 2, 3)), product((-1, 1), repeat=3)):
        clause = tuple(v*s for v, s in zip(order, signs))
        _, _, (block,) = print_native([clause], mode)
        proof = InputProof(block)
        step = recover_source_clause(proof, block, mode)
        assert proof.steps[step].clause == set(clause)
        inferences = sum(node.rule == "resolution" for node in proof.steps)
        assert inferences == 9
        stats["native-to-source resolutions"] += inferences
        stats["signed native blocks"] += 1
    return stats


def resolved_trace(form, mode, verifier):
    q = max(abs(lit) for row in form for lit in row)
    decorated = mode == "decorated"
    if mode == "raw":
        old_count, old_rows, blocks = q, form, []
        description = sign_vector(form)
    else:
        _, old_count, blocks = print_native(form, decorated)
        old_rows = [row for block in blocks for row in block]
        stride = 7 if decorated else 5
        description = [int(block[j*stride][2] > 0) for block in blocks for j in range(3)]
        assert description == sign_vector(form)
    exact = verifier != "raw gap"
    checks = old_rows if verifier == "full scan" else form
    if exact:
        definitions, states, layers = print_verifier(old_count, checks)
        passing = states[-1][0]+1
        trace_offset = old_count+3+9*len(checks)
    else:
        flags = clause_flags(form)
        definitions = [row for i, (parents, table) in enumerate(flags, old_count)
                       for row in defining_rows(parents, table, i)]
        comparator, output = strict_gap_comparator(len(form))
        definitions += circuit_rows(old_count, len(form), comparator)
        passing = old_count+output+1
        trace_offset = old_count+len(form)+len(comparator)
    scopes = [tuple(abs(l)-1 for l in row) for row in form]
    circuit, output = exhaustive_decision_circuit(scopes)
    trace = printed_circuit(trace_offset, description, circuit)
    decision = trace_offset+output+1
    link = (-passing, decision)
    proof = InputProof([*old_rows, *definitions, *trace, link])
    if mode != "raw" and verifier != "full scan":
        old_nodes = [recover_source_clause(proof, block, decorated) for block in blocks]
        assert all(proof.steps[node].clause == set(row) for node, row in zip(old_nodes, form))
    else:
        old_nodes = [proof.premise(row) for row in checks]
    if exact:
        good = prove_scanner_pass(proof, old_count, checks, old_nodes, states, layers)
    else:
        flag_units = prove_clause_flags(proof, old_count, form, old_nodes)
        _, gate_units = propagate_gates(proof, [1]*len(form), flag_units, comparator, old_count)
        good = gate_units[passing-old_count-1]
    assert proof.steps[good].clause == {passing}
    desc_units = [proof.premise((trace_offset+i+1 if b else -(trace_offset+i+1),))
                  for i, b in enumerate(description)]
    actual, units = propagate_gates(proof, description, desc_units, circuit, trace_offset)
    assert actual[output] == 0
    rejected = units[output]
    acceptance = proof.resolve(good, proof.premise(link), passing)
    refuted = proof.resolve(acceptance, rejected, decision)
    used = replay(proof, refuted)
    assert proof.premise(link) in proof.trace(refuted)
    assert max(len(s.clause) for s in proof.steps) <= 5
    return used, sum(s.rule == "resolution" for s in proof.steps), len(trace), len(definitions)


def proof_controls():
    corners = [tuple((i+1)*s for i, s in enumerate(signs)) for signs in product((-1, 1), repeat=3)]
    stats = Counter()
    for form in (corners, corners+list(reversed(corners))):
        assert all(32*sum(not passed(row, x) for row in form) >= 3*len(form) for x in range(8))
        for mode, program in product(("raw", "bare", "decorated"), ("source scan", "full scan", "raw gap")):
            used, resolved, trace, gates = resolved_trace(form, mode, program)
            stats["replayed proof nodes in final derivations"] += used
            stats["checked resolution inferences"] += resolved
            stats["printed independent computation rows"] += trace
            stats["printed verifier rows"] += gates
            stats["complete one-link refutations"] += 1
    return stats


def semantic_and_comparator_controls():
    stats = Counter()
    corners = [tuple((i+1)*s for i, s in enumerate(bits)) for bits in product((-1, 1), repeat=3)]
    for take in range(1, 256):
        form = [row for j, row in enumerate(corners) if take >> j & 1]
        scopes = [tuple(abs(l)-1 for l in row) for row in form]
        circuit, output = exhaustive_decision_circuit(scopes)
        calculated = evaluate_gates(sign_vector(form), circuit)[output]
        _, _, layers = print_verifier(3, form)
        witnesses = [all(passed(row, x) for row in form) for x in range(8)]
        assert calculated == any(witnesses)
        for decision in (0, 1):
            linked = []
            for x, expected in enumerate(witnesses):
                s = 0
                for _, layer in layers:
                    s = apply_layer(layer, x)[s]
                assert (s == 0) == expected
                linked.append(s != 0 or bool(decision))
                stats["true verifier/decision output combinations"] += 1
            assert all(linked) == (decision == 1 or not any(witnesses))
            if decision == calculated:
                assert all(linked)
            stats["universal witness-link validity tests"] += 1
    for n in (1, 8, 11, 16, 32, 33, 64, 96):
        gates, out = strict_gap_comparator(n)
        for losses in range(n+1):
            for flags in ([0]*losses+[1]*(n-losses), [1]*(n-losses)+[0]*losses):
                assert bool(evaluate_gates(flags, gates)[out]) == (32*losses < 3*n)
                stats["original strict-gap comparator words"] += 1
    return stats


if __name__ == "__main__":
    print("Original clauses derived from their two numbered prints", source_recovery())
    print("Actual circuit traces with an explicit witness correctness clause", proof_controls())
    print("Semantic consequence and strict threshold", semantic_and_comparator_controls())
