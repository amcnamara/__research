"""Return the original clique word or a narrow proof after reading the universal join."""

from itertools import combinations

from coloring_certificates_on_numbered_half_clique_clauses import (
    ColorArm, adjacency_lists, charge_arm, export_native_proof,
)
from width_three_consequences_of_numbered_clique_panels import LiteralGateProof, NumberedCliqueInput


def wide_negative_unit(solver, negative_unit, names):
    """Derive (-b OR names) by pure width-three resolutions from (-b) with fixed gates."""
    b, = (-x for x in solver.clause(negative_unit))
    prefix = b
    expand = []
    for literal in names:
        gate = solver.gate("and", prefix, -literal, fresh=True)
        reason = solver.facts[frozenset((-gate, prefix))]
        negative_unit = solver.resolve(reason, negative_unit, prefix)
        expand.append((gate, solver.facts[frozenset((gate, -prefix, literal))]))
        prefix = gate
    for gate, reason in reversed(expand):
        negative_unit = solver.resolve(reason, negative_unit, gate)
    return negative_unit


def triangle_arms(adjacency, core, centers):
    """At each center all its residual neighbors must form an independent set."""
    core = tuple(core)
    residual = set(range(len(adjacency))) - set(core)
    for v in centers:
        neighbors = adjacency[v] & residual
        if any(b in adjacency[a] for a, b in combinations(neighbors, 2)):
            raise ValueError("the center is in a residual triangle")
        suppressed = residual - neighbors - {v}
        colors = [len(core)] * len(adjacency)
        colors[v] += 1
        for index, site in enumerate(core):
            colors[site] = index
        yield ColorArm(v+1, tuple(colors), frozenset(suppressed))


def sorter_upper_rows(native):
    result = {native.solver.facts[frozenset((native.success,))]}
    for _, _, _, _, conjunction, disjunction in native.comparators:
        result.update(conjunction | disjunction)
    return result


def joined_triangle_result(printed):
    """Return ('word', native bits), ('proof', native certificate), or None outside the join."""
    data = NumberedCliqueInput(printed)
    h = data.n // 2
    adjacency = adjacency_lists(data.graph, data.n)
    core = tuple(i for i, group in enumerate(adjacency) if len(group) == data.n-1)[:h-3]
    if len(core) < h-3:
        return None
    residual = sorted(set(range(data.n)) - set(core))
    for triple in combinations(residual, 3):
        if all(b in adjacency[a] for a, b in combinations(triple, 2)):
            word = data.host.lift({v+1 for v in (*core, *triple)})
            word.extend(bytes(3*len(data.graph)))
            return "word", word
    plan = tuple(triangle_arms(adjacency, core, residual))
    native = LiteralGateProof(data)
    context = sorter_upper_rows(native)
    context.update(charge_arm(native, arm) for arm in plan)
    root = native.solver.propagate(context, {})
    assert root is not None and not native.solver.clause(root)
    return "proof", export_native_proof(native, plan, root)
