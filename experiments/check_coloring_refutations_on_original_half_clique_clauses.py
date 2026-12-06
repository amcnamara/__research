"""Verify source-only coloring choices, native proof traces and each one-edge repair."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_literal_gate_extraction_on_the_numbered_half_clique_host import check_native_proof
from check_width_refutations_on_balanced_permission_boxes import z3_check
from coloring_certificates_on_numbered_half_clique_clauses import (
    numbered_coloring_refutation, visible_plan,
)
from width_three_consequences_of_numbered_clique_panels import NumberedCliqueInput, public_host


def cycle(start, length):
    return {tuple(sorted((start+i, start+(i+1) % length))) for i in range(length)}


def joins(cycles, clique, n):
    blocks = [set(range(clique))]
    edges = set(combinations(range(clique), 2))
    for j in range(cycles):
        start = clique + 5*j
        blocks.append(set(range(start, start+5)))
        edges |= cycle(start, 5)
    assert 5*cycles+clique <= n
    for first, second in combinations(blocks, 2):
        edges.update(tuple(sorted((a, b))) for a in first for b in second)
    return edges


def bits(edges, n):
    return tuple(int(e in edges) for e in combinations(range(n), 2))


def check_plan(plan, edges, n):
    h = n//2
    assert len(plan) == 1 and plan[0].guard == 0 or (
        len(plan) == 2 and plan[0].guard == -plan[1].guard and plan[0].guard < 0)
    for arm in plan:
        assert len(arm.colors) == n and 0 <= min(arm.colors) <= max(arm.colors) < h-1
        if arm.guard > 0:
            v = arm.guard-1
            expected = {i for i in range(n) if i != v and tuple(sorted((v, i))) not in edges}
        else:
            expected = {-arm.guard-1} if arm.guard else set()
        assert set(arm.suppressed) == expected
        for a, b in edges:
            assert a in expected or b in expected or arm.colors[a] != arm.colors[b]


def all_six_vertex_graphs():
    n = 6
    slots = tuple(combinations(range(n), 2))
    triangle_masks = [sum(1 << slots.index(e) for e in combinations(q, 2))
                      for q in combinations(range(n), 3)]
    outcomes = Counter()
    for mask in range(1 << len(slots)):
        graph = tuple(mask >> i & 1 for i in range(len(slots)))
        edges = {e for e, present in zip(slots, graph) if present}
        plan = visible_plan(graph, n)
        has_triangle = any(mask & q == q for q in triangle_masks)
        if plan:
            assert not has_triangle
            check_plan(plan, edges, n)
        outcomes[has_triangle, len(plan)] += 1
    assert sum(outcomes.values()) == 32768 and not outcomes[True, 1] and not outcomes[True, 2]
    return dict(outcomes)


def growing_graphs():
    rng = Random(912760)
    checks = Counter()
    for h in range(3, 13):
        n = 2*h
        for number in (1, 2):
            clique = h - 2*number - 1
            if clique < 0 or 5*number + clique > n:
                continue
            edges = joins(number, clique, n)
            for _ in range(12):
                order = list(range(n))
                rng.shuffle(order)
                shuffled = {tuple(sorted((order[a], order[b]))) for a, b in edges}
                plan = visible_plan(bits(shuffled, n), n)
                assert len(plan) == (2 if number == 1 else 0)
                if plan:
                    check_plan(plan, shuffled, n)
                checks[number] += 1
    return dict(checks)


def check_repaired_words(host, graph, certificate, physical_leaves):
    n, h = host.network.vertices, host.network.target
    slots = list(combinations(range(n), 2))
    active = {e for e, on in zip(slots, graph) if on}
    first = len(host.fields)+1
    signed_rows = list(host.printed_permissions(graph))
    repairs = clauses = necessary = 0
    used_permissions = 0
    for j, e in enumerate(slots):
        if graph[j]:
            continue
        a = first + 3*j
        old_clause = frozenset((-host.permissions[j], a, a+1))
        used_permissions += old_clause in physical_leaves
        rest = active | {e}
        clique = next((q for q in combinations(range(n), h) if all(p in rest for p in combinations(q, 2))), None)
        if clique is None:
            continue
        assert old_clause in physical_leaves
        original = host.lift({v+1 for v in clique})
        value = [*original, *([0] * (3*len(graph)))]
        assert len(value) == certificate.variables+1
        assert all(any(value[abs(lit)] == (lit > 0) for lit in row) for row in host.clauses)
        failed = [row for row in signed_rows if not any(value[abs(lit)] == (lit > 0) for lit in row)]
        assert len(failed) == 1 and frozenset(failed[0]) == old_clause
        # Reusing that clique on the original sign, each of six nonzero private assignments
        # satisfies the edge restriction and violates its own single zero-pad clause.
        required = {old_clause}
        block = signed_rows[8*j:8*j+8]
        for state in product((0, 1), repeat=3):
            if not (state[0] or state[1]):
                continue
            value[a:a+3] = state
            singleton = [row for row in block if not any(value[abs(lit)] == (lit > 0) for lit in row)]
            assert len(singleton) == 1
            required.add(frozenset(singleton[0]))
        value[a:a+3] = (0, 0, 0)
        assert len(required) == 7 and required <= physical_leaves
        assert {frozenset(row) for row in block} & physical_leaves == required
        necessary += len(required)
        new_graph = list(graph)
        new_graph[j] = 1
        assert all(any(value[abs(lit)] == (lit > 0) for lit in row)
                   for row in host.printed_permissions(new_graph))
        repairs += 1
        clauses += len(host.clauses) + len(signed_rows)
    return repairs, used_permissions, necessary, clauses


def native_case(n, edges, expected_arms):
    host = public_host(n)
    graph = bits(edges, n)
    printed = [*host.clauses, *host.printed_permissions(graph)]
    rng = Random(8800+n+len(edges))
    rng.shuffle(printed)
    for i in range(0, len(printed), 1291):
        printed[i] = tuple(reversed(printed[i]))
    certificate = numbered_coloring_refutation(printed)
    if not expected_arms:
        assert certificate is None
        assert not any(all(e in edges for e in combinations(q, 2)) for q in combinations(range(n), n//2))
        z3_check(printed, len(host.fields)+3*len(graph), False)
        return len(printed), "no color proof", 0
    data = NumberedCliqueInput(printed)
    assert data.graph == graph and len(certificate.plan) == expected_arms
    check_plan(certificate.plan, edges, n)
    assert certificate.truth == data.variables+1
    for i, (g, op, a, b) in enumerate(certificate.definitions, certificate.truth+1):
        assert g == i and op in ("and", "or") and 0 < abs(a) < g and 0 < abs(b) < g
    proof = certificate.proof
    assert certificate.root == len(proof.steps)-1 and not proof.steps[-1].clause
    assert all(step.rule in ("A", "resolution") for step in proof.steps)
    stats = check_native_proof(data, proof, (certificate.root,), certificate.definitions,
                               certificate.truth, lambda lit: lit)
    assert stats[0] == len(proof.steps)
    leaves = {step.clause for step in proof.steps if step.rule == "A" and
              all(abs(x) <= data.variables for x in step.clause)}
    repairs = check_repaired_words(host, graph, certificate, leaves)
    return len(printed), len(certificate.definitions), stats, repairs


if __name__ == "__main__":
    print("All labelled six-vertex graphs", all_six_vertex_graphs(), flush=True)
    print("Arbitrarily relabelled one- and two-cycle joins", growing_graphs(), flush=True)
    tests = [
        ("balanced", 6, {(a, b) for a in range(3) for b in range(3, 6)}, 1),
        ("bipartite cycle", 6, cycle(0, 6), 1),
        ("odd cycle and isolate", 6, joins(1, 0, 6), 2),
        ("joined vertex and odd cycle", 8, joins(1, 1, 8), 2),
        ("two joined odd cycles", 10, joins(2, 0, 10), 0),
    ]
    for label, n, edges, arms in tests:
        print(label, native_case(n, edges, arms), flush=True)
