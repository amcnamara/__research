"""Check every small permission word, the dense fixed-set obstruction, and original clauses."""

from collections import Counter
from itertools import combinations
from random import Random

from check_bracketing_matching_and_hall_words_on_positive_permissions import present_cross
from check_joint_certificates_on_fixed_bipartite_hosts import check_words
from check_joint_words_on_an_installed_augmenting_path_host import full_coefficients, scatter
from check_literal_gate_extraction_on_the_numbered_half_clique_host import check_native_proof
from check_named_hall_cliques_on_positive_cross_permissions import read
from check_named_hall_cuts_with_one_unmatched_pair import full_matchings
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from coloring_certificates_on_numbered_half_clique_clauses import ColorArm, proof_for_color_plan
from joint_words_on_an_installed_augmenting_path_host import arc_cell, dense_arcs, joint_words, path_host
from naming_hall_cliques_on_positive_cross_permissions import native_wires
from two_uninverted_opposite_arcs_for_named_matching_certificates import opposite_arc_words
from width_three_consequences_of_numbered_clique_panels import NumberedCliqueInput, public_host


def ports(n):
    if n == 3:
        outside = ((0, 1), (0, 2), (1, 3), (2, 3))
    elif n == 4:
        outside = ((0, 1), (0, 2), (1, 4), (2, 4), (0, 3), (3, 4), (0, 4))
    else:
        raise ValueError("expected a side-three or side-four fixture")
    return (*outside, (1, 2), (2, 1))


def small_hosts(n):
    arcs = ports(n)
    host, _ = path_host(n, arcs)
    base = ((1 << (n*n))-1) ^ host
    cells = [arc_cell(n, *a) for a in arcs]
    masks = [base | scatter(z, cells) for z in range(1 << len(cells))]
    matchings = full_matchings(n)
    truth = [int(all(p & y for p in matchings)) for y in masks]
    stride = 1 << (len(arcs)-2)
    modes = Counter(tuple(truth[z+j*stride] for j in range(4)) for z in range(stride))
    assert set(modes) == {(0, 0, 0, 0), (1, 1, 1, 1), (0, 1, 0, 1), (0, 0, 1, 1)}
    # The last (backwards) arc is fixed permitted, so it is absent in the ordered restriction.
    coefficient = full_coefficients(truth[2*stride:])[-1]
    assert abs(coefficient) == 1
    records = []
    for name, built, falling, zero in (
            ("opposite pair", opposite_arc_words(n, arcs, 1, 2), False, False),
            ("old free", joint_words(n,arcs,free_padding=True), False, False),
            ("zero inactive", joint_words(n,arcs), False, True),
            ("falling free", joint_words(n,arcs,free_padding=True,falling_tag=True), True, False)):
        program = built.program
        expected = ((len(arcs)-2).bit_length() if name == "opposite pair" else
                    (len(arcs) - int(name == "old free")).bit_length())
        assert program.circuit.ops.count(2) == len(program.circuit.inversions) == expected
        outputs = check_words(n, program, built.optional, masks, falling_tag=falling, zero_padding=zero)
        assert [int(tag) for tag, _ in outputs] == truth
        if name == "opposite pair":
            # Every physical output (including both Hall rails and the tag) rises on each raw square.
            raw_wires = (program.tag, *program.matching, *(w for pair in program.vertices for w in pair))
            for z in range(stride):
                inputs = [sum(((masks[z+j*stride] >> cell) & 1) << j for j in range(4))
                          for cell in built.optional]
                values = program.circuit.evaluate(inputs, 15)
                assert all(values[w] in (0, 8, 10, 12, 14, 15) for w in raw_wires)
        records.append((name, len(program.circuit.ops), expected))
    print("Cyclic fixture, raw masks, four-corner laws, ordered coefficient, emitted circuits",
          n, len(masks), sorted(modes.items()), coefficient, records, flush=True)


def dense_pairs(n):
    arcs = dense_arcs(n)
    cells = [arc_cell(n, *a) for a in arcs]
    matchings = full_matchings(n)
    # In this dense host every non-pair cross cell is optional. Installed cells stay missing.
    truth = [int(all(scatter(z, cells) & p for p in matchings)) for z in range(1 << len(cells))]
    good = []
    counts = Counter()
    for i, j in combinations(range(len(arcs)), 2):
        local = Counter()
        for outside in range(len(truth)):
            if outside & ((1 << i) | (1 << j)):
                continue
            square = tuple(truth[outside | ((k & 1) << i) | ((k >> 1) << j)] for k in range(4))
            local[square] += 1
        failures = local[(0,0,0,1)] + local[(0,1,1,1)]
        assert (failures == 0) == (arcs[i] == arcs[j][::-1])
        if not failures:
            good.append((arcs[i], arcs[j]))
        counts.update(local)
    print("All dense two-port slices, good fixed pairs, AND and OR obstructions", n,
          sum(counts.values()), good, counts[(0,0,0,1)], counts[(0,1,1,1)], flush=True)


def near_dense():
    n = 12
    excluded = {(3, 1), (4, 1), (5, 1), (6, 1)}
    arcs = tuple(a for a in dense_arcs(n) if a not in excluded)
    assert len(arcs) == 129 and all(a in arcs for a in dense_arcs(n) if a[0] < a[1])
    built = opposite_arc_words(n, arcs, 1, 2)
    previous = joint_words(n,arcs,free_padding=True)
    assert len(built.program.circuit.inversions) == 7 and previous.program.circuit.ops.count(2) == 8
    host, _ = path_host(n, arcs)
    base = ((1 << (n*n))-1) ^ host
    rng = Random(306129)
    masks = [base | scatter(rng.getrandbits(129), built.optional) for _ in range(24)]
    for u in range(1, n):
        # A source-to-sink path or the boundary of an actual source cut.
        path = (1 << arc_cell(n, 0, u)) | (1 << arc_cell(n, u, n))
        cut = sum(1 << arc_cell(n,i,j) for i,j in arcs if i in (0,u) and j not in (0,u))
        background = base | scatter(rng.getrandbits(129), built.optional)
        masks.extend((background & ~path, background | cut))
    for circuit in (built, previous):
        check_words(n, circuit.program, circuit.optional, masks)
    print("Side twelve, independent ports, complete graph controls, paid counts and entries",
          len(arcs), len(masks), [(p.program.circuit.ops.count(2), len(p.program.circuit.ops))
                                 for p in (built,previous)], flush=True)


def native_crossing():
    n = 4
    arcs = ports(n)
    _, fixed = path_host(n, arcs)
    only_path = sum(1 << arc_cell(n,u,v) for u,v in ((0,1), (1,2), (2,4)))
    low = ((1 << (n*n))-1) ^ (only_path | fixed)
    high = low | (1 << arc_cell(n,1,2))
    pairs = tuple(combinations(range(2*n+2), 2))
    host = public_host(2*n+2)
    parsed = []
    for y in (low, high):
        graph = tuple(int(present_cross(i,j,n,y)) for i,j in pairs)
        rows = [*host.clauses, *host.printed_permissions(graph)]
        Random(97931).shuffle(rows)
        rows[0] = tuple(reversed(rows[0]))
        data = NumberedCliqueInput(rows)
        received = sum(1 << (n*i+j-n) for (i,j),v in zip(pairs,data.graph,strict=True)
                       if i < n <= j < 2*n and v)
        assert received == y
        parsed.append((rows, data, received))

    built = opposite_arc_words(n, arcs, 1, 2)
    program = built.program
    wires = native_wires(program,host)
    inputs = [sum(((received >> cell) & 1) << k for k, (_,_,received) in enumerate(parsed))
              for cell in built.optional]
    values = program.circuit.evaluate(inputs, 3)
    assert values[program.tag] == 2 and program.circuit.ops.count(2) == 3
    matched = read(program.matching, values, 0)
    picked = read([pair[0] for pair in program.vertices], values, 1)
    assert matched & only_path == only_path and read(program.matching, values, 1) == (1 << (n*n))-1
    field = bytearray(values[w] >> 1 & 1 for w in wires)
    selected = {i+1 for i in range(2*n) if picked >> i & 1}
    assert field == host.lift(selected) + bytes(3*len(host.permissions))

    def failures(word, rows):
        return sum(not any(word[abs(lit)] == (lit > 0) for lit in row) for row in rows)

    literal = [failures(field, rows) for rows,_,_ in parsed]
    assert literal == [1,0]
    odd = PermissionHost(2*n+1, n+1)
    odd_rows = [*odd.clauses, *odd.printed_permissions(
        tuple(int(present_cross(i,j,n,parsed[1][2])) for i,j in combinations(range(2*n+1), 2)))]
    odd_wires = native_wires(program,odd)
    odd_values = program.circuit.evaluate(inputs,3)
    assert not failures(bytearray(odd_values[w] >> 1 & 1 for w in odd_wires), odd_rows)
    assert program.circuit.ops.count(2) == 3
    data = parsed[0][1]
    colors = (*range(n), *(next(i for i in range(n) if matched >> (n*i+j) & 1)
                            for j in range(n)), 0, 0)
    assert all(colors[i] != colors[j] for (i,j),v in zip(pairs,data.graph,strict=True) if v)
    arm = proof_for_color_plan(data,(ColorArm(0,colors,frozenset()),))
    assert not arm.proof.steps[arm.root].clause
    proof = check_native_proof(data,arm.proof,(arm.root,),arm.definitions,arm.truth,lambda v:v)
    print("Nine-port native crossing, input masks, matching/clique, even/odd literal counts, "
          "stale/current losses, negative proof lines/axioms/ternaries",
          (low,high), (matched,picked), (len(parsed[1][0]),len(odd_rows)), literal, proof, flush=True)


if __name__ == "__main__":
    for side in (3,4):
        small_hosts(side)
        dense_pairs(side)
    near_dense()
    native_crossing()
