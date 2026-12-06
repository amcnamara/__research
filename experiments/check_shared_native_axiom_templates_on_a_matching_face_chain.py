"""Enable real width-three proof templates and verify four mandatory changes of native leaves."""

from itertools import combinations, permutations

from check_missing_matchings_in_numbered_half_clique_proof_leaves import (
    CROSS, native_stream, proof_leaves, read_packets,
)
from coloring_certificates_on_numbered_half_clique_clauses import ColorArm, proof_for_color_plan
from forced_changes_of_named_bipartite_matching_witnesses import facet_chain, mask_of
from signed_instructions_for_numbered_half_clique_proofs import (
    dual_rail_matching, matching_enable_circuit, run_inverter,
)
from width_three_consequences_of_numbered_clique_panels import NumberedCliqueInput, public_host


def received_rows(host, mask):
    missing = {e for i, e in enumerate(CROSS) if mask >> i & 1}
    return native_stream(host, missing, proof_order=True)


def selected(side, mask):
    bits = tuple(mask >> i & 1 for i in range(side*side))
    opposite, _, _ = run_inverter(bits, (1,)*(side*side).bit_length(), 11)
    return tuple(j for _, j in dual_rail_matching(side, bits, opposite))


def template_replay():
    host = public_host(8)
    program, wires = matching_enable_circuit(3)
    assert len(wires) == 9 and not any(len(parents) == 1 for _, parents in program.gates)
    orders = tuple(permutations(range(3)))
    chain = facet_chain(3, selected)
    assert [mask for mask,_ in chain] == [511, 510, 254, 246, 244]
    choices = [selected(3, mask) for mask in range(512)]
    used, all_enabled, one_hot = [], 0, 0
    for order in orders:
        minimal = mask_of(order)
        base = received_rows(host, minimal)
        data = NumberedCliqueInput(base)
        colors = tuple(range(3)) + tuple(order.index(j) for j in range(3)) + (0, 0)
        cert = proof_for_color_plan(data, (ColorArm(0, colors, frozenset()),))
        physical, nodes = proof_leaves(cert, base)
        _, needed = read_packets(base, host)
        assert set(needed) >= {CROSS[i] for i in range(9) if minimal >> i & 1}
        for edge in zip(range(3), (v+3 for v in order)):
            assert needed[edge] <= physical
        variable_axioms = {}
        first = len(host.fields)+1
        for j, z in enumerate(host.permissions):
            a = first+3*j
            denied = frozenset((-z, a, a+1))
            enabled = frozenset((-z, -a, a+1))
            if denied in physical or enabled in physical:
                variable_axioms[j] = (denied in physical, enabled in physical)
        # In the public restriction, only nine switch rows vary among actual streams.
        cross_index = {v: i for i,v in enumerate(CROSS)}
        public_edges = tuple(combinations(range(8), 2))
        changed = {cross_index[public_edges[j]]: pair for j,pair in variable_axioms.items()
                   if public_edges[j] in cross_index}
        assert set(changed) == {i for i in range(9) if minimal >> i & 1}
        assert all(pair == (True, False) for pair in changed.values())
        for mask, chosen in enumerate(choices):
            legal = all(mask >> i & 1 for i in changed)
            assert legal == (mask & minimal == minimal)
            all_enabled += int(legal)
            if chosen == order:
                assert legal
                one_hot += 1
        # Physically check the reused template on its actual new clause stream.
        for k, (mask, current) in enumerate(chain):
            if tuple(current) != order:
                continue
            rows = received_rows(host, mask)
            replay, lines = proof_leaves(cert, rows)
            assert replay == physical and lines == nodes
            if k+1 < len(chain):
                next_mask, _ = chain[k+1]
                changed_bit = (next_mask^mask).bit_length()-1
                old_required = needed[CROSS[changed_bit]]
                later = received_rows(host, next_mask)
                present = {frozenset(row) for row in later if max(map(abs, row)) > len(host.fields)}
                assert len(old_required - present) == 1
                assert old_required <= replay
            used.append((k, mask, order, nodes, len(replay)))
    assert one_hot == 247 and all_enabled == 6*64 and len(used) == 5
    return len(program.gates), all_enabled, one_hot, sorted(used)


if __name__ == "__main__":
    print("Shared monotone matcher gates, all qualifying and selected templates, physical face chain",
          template_replay(), flush=True)
