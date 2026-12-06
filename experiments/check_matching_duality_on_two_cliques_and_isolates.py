"""Literal positive restriction of CLIQUE to the increasing dual of bipartite matching."""

from itertools import combinations, permutations
from random import Random

from check_first_negation_on_total_bipartite_matching import max_ranks, rank_by_augmentation, rook_placements
from check_shared_negations_on_matching_products import negations, pack
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from located_permissions_in_matching_and_clique_circuits import substitute
from sampling_test_graphs_for_bounded_negation_matching_circuits import draw_graph


ZERO, ONE = -2, -1


def clique_projection(vertices, threshold):
    """One constant or positive row-major cross bit for every unordered vertex pair."""
    if not 2 <= threshold <= vertices:
        raise ValueError("expected a clique threshold between two and the vertex count")
    side = min(threshold - 1, vertices - threshold + 1)
    joined = threshold - side - 1
    core_end = 2 * side
    join_end = core_end + joined
    labels = []
    for i, j in combinations(range(vertices), 2):
        if j >= join_end:
            edge = ZERO
        elif j >= core_end or j < side or i >= side:
            edge = ONE
        else:
            edge = side * i + j - side
        labels.append(edge)
    return side, labels


def materialize(vertices, labels, permissions):
    graph = [0] * vertices
    for (i, j), label in zip(combinations(range(vertices), 2), labels, strict=True):
        if label == ONE or (label >= 0 and permissions >> label & 1):
            graph[i] |= 1 << j
            graph[j] |= 1 << i
    return graph


def maximum_clique(graph):
    best = 0

    def visit(candidates, chosen):
        nonlocal best
        if chosen.bit_count() > best.bit_count():
            best = chosen
        while chosen.bit_count() + candidates.bit_count() > best.bit_count():
            bit = candidates & -candidates
            candidates ^= bit
            visit(candidates & graph[bit.bit_length() - 1], chosen | bit)

    visit((1 << len(graph)) - 1, 0)
    return best


def build_signed_clique(vertices, threshold):
    pairs = {p: i for i, p in enumerate(combinations(range(vertices), 2))}
    circuit = Circuit(len(pairs))
    terms = []
    for i, vertices_of_clique in enumerate(combinations(range(vertices), threshold)):
        tests = [pairs[p] for p in combinations(vertices_of_clique, 2)]
        if i % 3:
            terms.append(circuit.fold(8, tests, 1))
        else:
            # One De Morgan version exercises shared physical NOT wires in the input circuit.
            failed = circuit.fold(14, (circuit.gate(1, (w,)) for w in tests), 0)
            terms.append(circuit.gate(1, (failed,)))
    return circuit, circuit.fold(14, terms, 0)


def dual_of(program):
    """Compute the Boolean dual without introducing a NOT for any input or for the output."""
    source, output = program
    dual = Circuit(source.inputs)
    wires = list(range(source.inputs))
    for table, parents in source.gates:
        if len(parents) == 2:
            table = {8: 14, 14: 8}[table]
        elif not parents:
            table = 1 - table
        elif len(parents) != 1 or table != 1:
            raise ValueError("expected a De Morgan circuit")
        wires.append(dual.gate(table, (wires[p] for p in parents)))
    return dual, wires[output]


def restricted_program(vertices, threshold):
    side, labels = clique_projection(vertices, threshold)
    circuit = Circuit(side * side)
    zero, one = circuit.gate(0, ()), circuit.gate(1, ())
    inputs = [zero if e == ZERO else one if e == ONE else e for e in labels]
    out = substitute(circuit, build_signed_clique(vertices, threshold), inputs)
    return circuit, out


def check_clique_ranks():
    cases = passed = near = 0
    half_cases = 0
    for side in range(1, 5):
        ranks = max_ranks(side, rook_placements(side))
        for vertices in (2 * side + 1, 2 * side + 2):
            threshold = (vertices + 1) // 2
            actual_side, labels = clique_projection(vertices, threshold)
            assert actual_side == side
            assert sorted(e for e in labels if e >= 0) == list(range(side * side))
            full = (1 << (side * side)) - 1
            for y in range(full + 1):
                graph = materialize(vertices, labels, y)
                witness = maximum_clique(graph)
                size = witness.bit_count()
                assert all(not (witness & ~(graph[i] | (1 << i)))
                           for i in range(vertices) if witness >> i & 1)
                assert size == 2 * side - ranks[full ^ y]
                assert (size >= threshold) == (ranks[full ^ y] < side)
                half_cases += 1
                near += size in (threshold - 1, threshold)
                passed += size >= threshold
    rng = Random(98277)
    for vertices in range(4, 18):
        for threshold in range(2, vertices + 1):
            side, labels = clique_projection(vertices, threshold)
            full = (1 << (side * side)) - 1
            for y in [0, full] + [rng.getrandbits(side * side) for _ in range(8)]:
                graph = materialize(vertices, labels, y)
                observed = maximum_clique(graph).bit_count()
                assert observed == threshold + side - 1 - rank_by_augmentation(side, full ^ y)
                cases += 1
    return half_cases, passed, near, cases


def check_circuit_dual():
    totals = [0, 0, 0]
    for vertices in range(3, 9):
        for threshold in range(2, vertices + 1):
            side, _ = clique_projection(vertices, threshold)
            if side > 3:
                continue
            ordinary = restricted_program(vertices, threshold)
            dual = dual_of(ordinary)
            assert len(negations(ordinary[0])) == len(negations(dual[0]))
            assert len(ordinary[0].gates) == len(dual[0].gates)
            nbits = 1 << (side * side)
            full = nbits - 1
            pattern = pack(range(nbits), side * side)
            universe = (1 << nbits) - 1
            answer = ordinary[0].evaluate(pattern, universe)[ordinary[1]]
            match = dual[0].evaluate(pattern, universe)[dual[1]]
            for x in range(nbits):
                target = rank_by_augmentation(side, x) == side
                assert bool(match >> x & 1) == target
                assert bool(answer >> (full ^ x) & 1) != target
                totals[0] += 1
            totals[1] += len(ordinary[0].gates)
            totals[2] += len(negations(ordinary[0]))
    return tuple(totals)


def check_draws():
    rng = Random(921812)
    cases = positives = 0
    for depth, side in ((0, 4), (0, 6), (1, 9), (1, 10)):
        for vertices in (2 * side + 1, 2 * side + 2):
            threshold = (vertices + 1) // 2
            _, labels = clique_projection(vertices, threshold)
            for _ in range(64):
                x, pm = draw_graph(side, depth, rng)
                y = ((1 << (side * side)) - 1) ^ x
                witnesses = maximum_clique(materialize(vertices, labels, y))
                assert (witnesses.bit_count() >= threshold) == (not pm)
                cases += 1
                positives += not pm
    return cases, positives


def shared_path_controls():
    vertices = 8
    path = (0, 3, 1, 4, 2, 5)
    missing = [tuple(sorted(pair)) for pair in zip(path, path[1:])]
    full = (1 << 9) - 1
    cross = [3 * i + (j - 3) for i, j in missing]
    base = full ^ sum(1 << bit for bit in cross)
    _, labels = clique_projection(vertices, 4)
    counts = []
    examples = []
    for bit in [None, *cross]:
        y = base if bit is None else base | (1 << bit)
        graph = materialize(vertices, labels, y)
        witnesses = [group for group in combinations(range(vertices), 4)
                     if all(graph[a] >> b & 1 for a, b in combinations(group, 2))]
        assert bool(witnesses) == (rank_by_augmentation(3, full ^ y) < 3)
        counts.append(len(witnesses))
        examples.append(witnesses[0] if witnesses else None)
    assert [i for i, count in enumerate(counts) if count] == [1, 3, 5]
    return counts, examples


def split_address_control():
    side = 4
    allowed = (0, 3)
    word = sum(1 << (i * side + j) for i in range(side) for j in allowed)
    high = {j // 2 for j in allowed}
    low = {j % 2 for j in allowed}
    accepted_virtual = sum(all(j // 2 in high and j % 2 in low for j in p)
                           for p in permutations(range(side)))
    true_routings = sum(all(word >> (i * side + j) & 1 for i, j in enumerate(p))
                        for p in permutations(range(side)))
    assert (rank_by_augmentation(side, word), accepted_virtual, true_routings) == (2, 24, 0)
    return accepted_virtual, true_routings


if __name__ == "__main__":
    print("half-clique masks, YES, threshold-adjacent, other threshold checks", check_clique_ranks())
    print("literal dual truth assignments, gates and shared NOTs", check_circuit_dual())
    print("pushed complete samples and positive clique labels", check_draws())
    print("shared eight-vertex path, four-clique counts and first witnesses", shared_path_controls())
    print("permutations from independent halves and from legal addresses", split_address_control())
