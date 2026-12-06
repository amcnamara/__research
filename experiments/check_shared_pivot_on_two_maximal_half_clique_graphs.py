"""One original width-three address proof with a pivot that actually changes its name."""

from itertools import combinations
from dataclasses import replace

from check_literal_gate_extraction_on_the_numbered_half_clique_host import check_native_proof
from coloring_certificates_on_numbered_half_clique_clauses import (
    adjacency_lists, charge_arm, export_native_proof,
)
from resolution_addresses_on_signed_half_clique_rows import (
    address_proof, replay, resolution_cubes, validate_schema,
)
from triangle_refutations_on_joined_half_clique_permissions import sorter_upper_rows, triangle_arms
from width_three_consequences_of_numbered_clique_panels import (
    LiteralGateProof, NumberedCliqueInput, internal, public_host,
)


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


def fixture():
    host = public_host(6)
    edges = tuple(combinations(range(6), 2))
    first, second = 956, 5044
    union = first | second
    def word(mask):
        return tuple((mask >> j) & 1 for j in range(len(edges)))

    def printed(bits):
        return [*host.clauses, *host.printed_permissions(bits)]
    union_data = NumberedCliqueInput(printed(word(union)))
    native = LiteralGateProof(union_data)
    solver = native.solver
    triangles = [t for t in combinations(range(6), 3)
                 if all(union >> edges.index(e) & 1 for e in combinations(t, 2))]
    assert triangles == [(0, 3, 4)]
    triangle, = triangles
    outside = sorted(set(range(6))-set(triangle))
    plan = tuple(triangle_arms(adjacency_lists(union_data.graph, 6), (), outside))
    reasons = sorter_upper_rows(native) | {charge_arm(native, arm) for arm in plan}
    selected = {v: solver.local((native.vertex[v+1],), reasons) for v in triangle}
    # Use the real two variable edge rows after deriving their output sites from the common body.
    data = NumberedCliqueInput(printed(word(first)))
    native.input = data
    indices = (edges.index((3, 4)), edges.index((0, 4)))
    assert [data.graph[j] for j in indices] == [0, 1]
    private = [len(host.fields)+1+3*j for j in indices]
    u, v = map(internal, private)
    w = internal(private[0]+2)
    # Finish the fixed pad proofs first. Otherwise the clause cache can reuse
    # (-v,b_f) from the enabled row instead of its seven fixed zero-pad axioms.
    zero_u = native.zero(private[0])
    extend_a = wide_negative_unit(solver, native.zero(private[0]+1), (v,))
    extend_b = wide_negative_unit(solver, native.zero(private[1]+1), (u, w))
    c = wide_negative_unit(solver, native.zero(private[0]+2), (v,))
    d = wide_negative_unit(solver, native.zero(private[1]), (u,))
    triggers = []
    for j, physical in zip(indices, private):
        a, b = edges[j]
        left, right = native.vertex[a+1], native.vertex[b+1]
        low, _ = native.products[left, right]
        clause = solver.facts[frozenset((low, -left, -right))]
        for label, wire in ((a, left), (b, right)):
            clause = solver.resolve(selected[label], clause, wire)
        sign = -1 if data.graph[j] else 1
        switch = native.raw((-host.permissions[j], sign*physical, physical+1))
        triggers.append(solver.proof.resolve(clause, switch, low))

    # Give the two source-dependent rows their own derivations even when a fixed
    # pad consequence agrees with the result on the first of the two inputs.
    a = solver.proof.resolve(triggers[0], extend_a, u+1)
    b = solver.proof.resolve(triggers[1], extend_b, v+1)
    # In the first input the resolvent moves from (u,w) to (u,v), in the other
    # it moves from (v,w) to (v). Use four fresh proof lines even if a fact is cached.
    joint = solver.proof.resolve(a, b, v)
    drop_w = solver.proof.resolve(joint, c, w)
    drop_v = solver.proof.resolve(drop_w, d, v)
    root = solver.proof.resolve(drop_v, zero_u, u)
    certificate = export_native_proof(native, plan, root)
    physical_u, physical_v = private
    target = frozenset((physical_u, physical_u+2))
    hidden, = [i for i, step in enumerate(certificate.proof.steps)
               if step.clause == target and abs(step.pivot) == physical_v]
    return data, certificate, hidden, indices, (first, second), word, printed


def main():
    data, cert, hidden, varying, masks, word, printed = fixture()
    host, n = data.host, data.n
    source = address_proof(data, cert, (hidden,))
    for invalid in (replace(source, truth=1),
                    replace(source, definitions=((source.truth, "and", 1, 2),)),
                    replace(source, instructions=(("A", (1,)),)),
                    replace(source, instructions=(("R", 0, 0, 0),)),
                    replace(source, instructions=(("A", -1),))):
        try:
            validate_schema(invalid, host)
        except ValueError:
            continue
        raise AssertionError("an invalid proof description passed validation")
    cubes = list(resolution_cubes(source, host))
    named = list(resolution_cubes(address_proof(data, cert), host))
    assert len(cubes) == 2 and len(named) == 1
    assert named[0][0] in [cube for cube, _ in cubes]
    all_edges = tuple(combinations(range(n), 2))
    triangles = tuple(sum(1 << all_edges.index(e) for e in combinations(t, 2))
                      for t in combinations(range(n), 3))
    def negative(mask):
        return all(mask & tri != tri for tri in triangles)
    maximals = [mask for mask in range(1 << len(all_edges)) if negative(mask) and
                all(not negative(mask | 1 << j) for j in range(len(all_edges)) if not mask >> j & 1)]
    def accepted(mask, cube):
        return all(allowed & (1 << ((mask >> j) & 1)) for j, allowed in cube.items())
    assert len(maximals) == 211
    assert sorted(x for x in maximals if any(accepted(x, c) for c, _ in cubes)) == sorted(masks)
    for mask in range(1 << len(all_edges)):
        hits = sum(accepted(mask, cube) for cube, _ in cubes)
        assert hits <= 1 and (not hits or negative(mask))
    actual_pivots = []
    for mask in (*masks, masks[0] | masks[1], masks[0] & masks[1]):
        bits = word(mask)
        proof, failed = replay(source, host, bits)
        if mask not in masks:
            assert failed == hidden and proof is None
            continue
        assert failed is None
        verifying = NumberedCliqueInput(printed(bits))
        counts = check_native_proof(verifying, proof, (len(proof.steps)-1,), source.definitions,
                                    source.truth, lambda x: x)
        assert counts[0] == len(source.instructions)
        actual_pivots.append(abs(proof.steps[hidden].pivot))
        print("maximal graph, physical pivot, proof lines, original proof leaves", mask,
              actual_pivots[-1], *counts[:2])
    assert actual_pivots == [len(host.fields)+1+3*j for j in reversed(varying)]
    print("full permission words, maximal negatives, fixed/omitted-pivot cells",
          1 << len(all_edges), len(maximals), len(named), len(cubes))


if __name__ == "__main__":
    main()
