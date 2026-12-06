"""Check original clause membership and every used resolution step in the native gate lift."""

from random import Random

from width_three_consequences_of_numbered_clique_panels import (
    LiteralGateProof, NumberedCliqueInput, public_host,
)


def gate_axioms(op, a, b, output):
    if op == "and":
        return ((-output, a), (-output, b), (output, -a, -b))
    assert op == "or"
    return ((output, -a), (output, -b), (-output, a, b))


def check_native_proof(data, proof, roots, definitions, constant, physical_name):
    """Verify original axioms, acyclic definitions and the closure of the requested roots."""
    extension = {frozenset((constant,))}
    for output, op, a, b in definitions:
        assert abs(a) < output and abs(b) < output
        extension.update(frozenset(c) for c in gate_axioms(op, a, b, output))
    used = set(roots)
    threes = assertions = 0
    for i in range(max(used), -1, -1):
        if i not in used:
            continue
        step = proof.steps[i]
        row = step.clause
        assert len(row) <= 3 and not any(-lit in row for lit in row)
        threes += len(row) == 3
        if step.rule == "A":
            if row not in extension:
                actual = tuple(physical_name(lit) for lit in row)
                assert len(actual) == 3 and data.pack(actual) in data.keys
                assertions += 1
            continue
        used.update(step.parents)
        assert all(k < i for k in step.parents)
        if step.rule == "weakening":
            assert proof.steps[step.parents[0]].clause <= row
            continue
        assert step.rule == "resolution"
        a, b = (proof.steps[k].clause for k in step.parents)
        pivot = step.pivot
        assert pivot in a and -pivot in b
        assert row == (a - {pivot}) | (b - {-pivot})
    return len(used), assertions, threes


def main():
    host = public_host(6)
    graph = [int((a <= 3) != (b <= 3)) for a, b in host.network.edges]
    printed = [*host.clauses, *host.printed_permissions(graph)]
    Random(12401).shuffle(printed)
    printed[0] = tuple(reversed(printed[0]))
    data = NumberedCliqueInput(printed)
    assert tuple(graph) == data.graph and len(data.keys) == 391896
    traced = LiteralGateProof(data)
    roots = {traced.solver.facts[frozenset((traced.success,))], *traced.forbidden.values()}
    for low, clauses in traced.products.values():
        roots.update(clauses)
        assert low not in traced.vertex
    for a, b, low, high, conjunction, disjunction in traced.comparators:
        roots.update(conjunction | disjunction)
        assert len({a, b, low, high}) == 4
    definitions = [(v, *record[:3]) for v, record in traced.solver.definitions.items()]
    result = check_native_proof(data, traced.solver.proof, roots, definitions, 1,
                                lambda lit: lit-1 if lit > 0 else lit+1)
    assert len(traced.products) == len(traced.comparators) == 15
    print("Physical scopes, proven exclusions, comparator gates, used proof lines/clauses/ternaries",
          len(data.keys), len(traced.forbidden), len(traced.comparators), result)


if __name__ == "__main__":
    main()
