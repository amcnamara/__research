"""Independently replay pure resolution, definitional extensions and physical matching words."""

from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations
from random import Random

from bounded_resolution_on_partial_permission_inputs import restrict_rows
from check_width_refutations_on_balanced_permission_boxes import z3_check
from definitional_width_three_proofs_for_hall_row_sets import (
    RowSetLayout, deficient_rows, matching_or_refutation, restricted_trace,
)
from random_scores_on_paired_permanent_prints import doubled_host, matrix_target, paired_panel_layout
from signed_determinants_of_paired_scores import lift_permutation


def matrix(n, rows, columns):
    return [[int(i not in rows or j not in columns) for j in range(n)] for i in range(n)]


def signed_pins(layout, graph):
    return {-bit for row, bits in zip(graph, layout.permissions)
            for value, bit in zip(row, bits) if not value}


def gate_rows(g, op, a, b):
    if op == "and":
        return ((-g, a), (-g, b), (g, -a, -b))
    assert op == "or"
    return ((g, -a), (g, -b), (-g, a, b))


def verified_axioms(layout):
    """Reconstruct the fixed witness CNF and the equivalences from their numbered inputs."""
    solver = layout.prover
    allowed = {(1,)}
    n = layout.n
    for i in range(n):
        assert layout.prefixes[i][:2] == [-1, layout.sites[i][0]]
        for j in range(n):
            site, bit = layout.sites[i][j], layout.permissions[i][j]
            assert (bit, site) == (2 + n*i + j, 2 + n*n + n*i + j)
            allowed.add((-site, bit))
            if j:
                op, a, b, _ = solver.definitions[layout.prefixes[i][j+1]]
                assert op == "or" and {a, b} == {layout.prefixes[i][j], site}
            for h in range(i):
                allowed.add((-site, -layout.sites[h][j]))
        allowed.add((layout.prefixes[i][-1],))
    first_gate = 2 + 2*n*n
    assert sorted(solver.definitions) == list(range(first_gate, solver.last+1))
    for g, (op, a, b, _) in solver.definitions.items():
        assert 0 < abs(a) < g and 0 < abs(b) < g
        allowed.update(gate_rows(g, op, a, b))
    result = {frozenset(row) for row in allowed}
    assert result == solver.axioms
    return result


def check_pure(proof, root, axioms):
    visited = proof.trace(root)
    assert not proof.steps[root].clause
    for i in visited:
        step = proof.steps[i]
        assert len(step.clause) <= 3
        if step.rule == "A":
            assert step.clause in axioms
            continue
        assert step.rule == "resolution"
        a, b = step.parents
        assert 0 <= a < i and 0 <= b < i
        left, right = proof.steps[a].clause, proof.steps[b].clause
        assert step.pivot in left and -step.pivot in right
        assert step.clause == (left - {step.pivot}) | (right - {-step.pivot})
    return len(visited), max(len(proof.steps[i].clause) for i in visited)


def verify_negative(layout, graph, allowed):
    pins = signed_pins(layout, graph)
    restricted = set(restrict_rows(allowed, pins))
    if layout.n >= 2:
        width_two_model(layout, graph, restricted)
    solver, root = layout.refute(graph)
    assert solver.axioms == allowed | {frozenset((lit,)) for lit in pins}
    trace = solver.proof.trace(root)
    used = {next(iter(step.clause)) for i in trace if (step := solver.proof.steps[i]).rule == "A"
            and len(step.clause) == 1} & pins
    proof, end = restricted_trace(solver.proof, root, pins)
    size, width = check_pure(proof, end, restricted)
    return size, width, len(used)


def width_two_model(layout, graph, restricted):
    """Every new definition can be obeyed even when the old ternary row axioms are omitted."""
    values = {1: True}
    for i, row in enumerate(graph):
        for j, bit in enumerate(row):
            values[layout.permissions[i][j]] = bool(bit)
            values[layout.sites[i][j]] = False

    def truth(lit):
        return values[abs(lit)] == (lit > 0)

    for g, (op, a, b, _) in layout.prover.definitions.items():
        if g <= layout.base_last:
            assert op == "or"
            values[g] = True
        else:
            values[g] = truth(a) and truth(b) if op == "and" else truth(a) or truth(b)
    assert all(any(truth(lit) for lit in row) for row in restricted if len(row) <= 2)


def check_positive_extension(layout, graph, matching, allowed):
    values = {1: True}
    for i, row in enumerate(graph):
        for j, bit in enumerate(row):
            values[layout.permissions[i][j]] = bool(bit)
            values[layout.sites[i][j]] = matching[i] == j

    def truth(lit):
        return values[abs(lit)] == (lit > 0)

    for wire, (op, a, b, _) in layout.prover.definitions.items():
        values[wire] = truth(a) and truth(b) if op == "and" else truth(a) or truth(b)
    assert all(any(truth(lit) for lit in row) for row in allowed)
    return len(allowed)


def standard_completion_checks():
    n = 3
    perms = tuple(permutations(range(n)))
    layouts, axiom_tables = {}, {}
    positives = negatives = lines = cells = 0
    for mask in range(1 << (n*n)):
        graph = [[mask >> (i*n+j) & 1 for j in range(n)] for i in range(n)]
        choices = [p for p in perms if all(graph[i][j] for i, j in enumerate(p))]
        selected, matching = deficient_rows(graph)
        if choices:
            assert not selected and matching in choices
            key = (0, 2)
            positives += 1
        else:
            assert selected and not matching
            key = selected
            negatives += 1
        if key not in layouts:
            layouts[key] = RowSetLayout(n, key)
            axiom_tables[key] = verified_axioms(layouts[key])
        if choices:
            cells += check_positive_extension(layouts[key], graph, matching, axiom_tables[key])
        else:
            size, _, _ = verify_negative(layouts[key], graph, axiom_tables[key])
            lines += size
    assert (positives, negatives) == (247, 265)
    return positives, negatives, lines, cells


def balanced_checks(n, exhaustive):
    r = (n+1)//2
    sets = list(combinations(range(n), r))
    # Every recorded layout sees its row indices only; every column set reuses its literal definitions.
    selected_sets = sets if exhaustive else [sets[0], sets[-1]]
    lengths = []
    used = total = proof_lines = 0
    digest = set()
    for rows in selected_sets:
        layout = RowSetLayout(n, rows)
        allowed = verified_axioms(layout)
        fixed = tuple((v, *desc[:3]) for v, desc in layout.prover.definitions.items())
        digest.add(sha256(repr(fixed).encode()).digest())
        samples = sets if exhaustive else [sets[0], sets[len(sets)//2], sets[-1]]
        for columns in samples:
            graph = matrix(n, rows, columns)
            assert deficient_rows(graph) == (rows, ())
            size, width, count = verify_negative(layout, graph, allowed)
            assert width == 3 and count == r*r
            total += 1
            proof_lines += size
            used += count
            assert tuple((v, *desc[:3]) for v, desc in layout.prover.definitions.items()) == fixed
        lengths.append((len(layout.prover.definitions), layout.prover.local_claims))
    assert len(digest) == len(selected_sets) and len(set(lengths)) == 1
    return total, used, proof_lines, lengths[0]


def wrong_row_tests():
    n = 5
    labels = list(combinations(range(n), 3))
    layout = RowSetLayout(n, labels[0])
    base = {line for row, line in layout.prover.facts.items() if row in layout.prover.axioms
            and max(map(abs, row)) <= layout.base_last}
    counts = Counter()
    for rows in labels:
        for columns in labels:
            graph = matrix(n, rows, columns)
            solver = layout.prover.fork()
            pins = {solver.axiom((lit,)) for lit in signed_pins(layout, graph)}
            bare = solver.propagate(base | pins, {}) is not None
            complete = solver.propagate(layout.final_context | pins, {}) is not None
            counts[rows == layout.selected, bare, complete] += 1
    assert counts == {(True, False, True): 10, (False, False, False): 90}
    return dict(counts)


def physical_checks(n):
    vertices, edges, base = doubled_host(n)
    core, fields, names = paired_panel_layout(vertices, edges)
    reps = (names[:n*n], names[base:base+n*n], names[2*base:])
    r = (n+1)//2
    rows = tuple(range(r))
    cols = tuple(range(n-r, n))
    graph = matrix(n, rows, cols)
    matching, (layout, pure, root) = matching_or_refutation(graph)
    assert matching is None and layout.selected == rows
    check_pure(pure, root, set(restrict_rows(verified_axioms(layout), signed_pins(layout, graph))))
    target = matrix_target(graph, len(fields), reps)
    z3_check([*core, *((-v,) for v, (_, on) in enumerate(target, 1) if not on)], len(fields), False)
    clauses = 0
    for i in rows:
        for j in cols:
            graph[i][j] = 1
            matching, proof = matching_or_refutation(graph)
            assert proof is None and matching[i] == j
            chosen = lift_permutation(n, matching) | (lift_permutation(n, tuple(range(n))) << base)
            bits = [False, *(v is not None and bool(chosen >> v & 1) for v in fields)]
            target = matrix_target(graph, len(fields), reps)
            assert all(on or not bits[v] for v, (_, on) in enumerate(target, 1))
            assert all(any(bits[abs(lit)] == (lit > 0) for lit in row) for row in core)
            clauses += len(core)
            graph[i][j] = 0
    return r*r, len(fields), clauses


def larger_controls():
    rng = Random(61307)
    summaries = []
    for n, r in ((4, 2), (8, 5), (11, 6)):
        for _ in range(3):
            rows = tuple(sorted(rng.sample(range(n), r)))
            allowed_cols = set(rng.sample(range(n), r-1))
            graph = [[rng.randrange(2) if i not in rows or j in allowed_cols else 0
                      for j in range(n)] for i in range(n)]
            found, positive = deficient_rows(graph)
            assert found and not positive
            layout = RowSetLayout(n, found)
            lines, width, _ = verify_negative(layout, graph, verified_axioms(layout))
            summaries.append((n, len(found), lines, width))
    return summaries


if __name__ == "__main__":
    print("All 512 ordinary matching inputs", standard_completion_checks(), flush=True)
    for n in (3, 5, 7):
        print("Balanced orbit, pins, pure lines and layout size", n,
              balanced_checks(n, n < 7), flush=True)
    print("Wrong row layout on unchanged input clauses", wrong_row_tests(), flush=True)
    print("General deficient sets", larger_controls(), flush=True)
    print("Literal repair words and native scores", [physical_checks(n) for n in (3, 5)], flush=True)
