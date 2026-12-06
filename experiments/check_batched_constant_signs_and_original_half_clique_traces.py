"""Test the signed proof interface, individual negative rails and original physical traces."""

from collections import Counter
from dataclasses import replace
from itertools import combinations, permutations, product
from math import prod

from check_literal_gate_extraction_on_the_numbered_half_clique_host import check_native_proof
from check_missing_matchings_in_numbered_half_clique_proof_leaves import (
    CROSS, PATH, native_stream, proof_leaves, read_packets,
)
from definitional_width_three_proofs_for_hall_row_sets import restricted_trace
from signed_instructions_for_numbered_half_clique_proofs import (
    batch_inverter, dual_rail_matching, numbered_instruction_result, run_inverter,
)
from width_three_consequences_of_numbered_clique_panels import NumberedCliqueInput, public_host


def check_timing(circuit, batches):
    stage = {wire: t for t, batch in enumerate(batches, 1) for wire in batch}
    assert sum(map(len, batches)) == len(stage)
    most_recent = [0]*circuit.inputs
    for i, (table, parents) in enumerate(circuit.gates, circuit.inputs):
        prior = max((most_recent[j] for j in parents), default=0)
        if i in stage:
            assert len(parents) == 1 and table == 1 and prior < stage[i]
            prior = stage[i]
        else:
            assert (len(parents), table) in ((0, 0), (0, 1), (2, 8), (2, 14))
        most_recent.append(prior)


def validate_units(signs):
    roots = [line for _, _, line in signs.events]
    count, physical, _ = check_native_proof(None, signs.proof, roots,
                                            signs.definitions, signs.truth, lambda lit: lit)
    assert not physical and count == len(signs.proof.steps)
    for bit, output, line in signs.events:
        assert signs.proof.steps[line].clause == {(-output if bit else output)}


def schedules():
    tested = invalid = bit_checks = 0
    for size in range(1, 9):
        patterns = 1 << size
        universe = (1 << patterns)-1
        coords = [sum(1 << m for m in range(patterns) if m >> i & 1) for i in range(size)]
        for rounds in (1, 2, 3):
            for budget in product(range(1, 5), repeat=rounds):
                enough = prod(b+1 for b in budget) >= size+1
                try:
                    circuit, outputs, groups = batch_inverter(size, budget)
                except ValueError:
                    assert not enough
                    invalid += 1
                    continue
                assert enough and all(len(group) <= b for group, b in zip(groups, budget))
                check_timing(circuit, groups)
                values = circuit.evaluate(coords, universe)
                assert all(values[out] == universe ^ coords[i] for i, out in enumerate(outputs))
                tested += 1
                bit_checks += size*patterns
    return tested, invalid, bit_checks


def nine_sites():
    count = unit_lines = 0
    graph_cases = Counter()
    for mask in range(512):
        bits = tuple(mask >> j & 1 for j in range(9))
        for schedule in ((9,), (1, 1, 1, 1), (4, 1), (2, 3)):
            opposite, signs, stages = run_inverter(bits, schedule, 3701)
            assert all(a+b == 1 for a,b in zip(bits, opposite, strict=True))
            validate_units(signs)
            assert all(len(group) <= b for group, b in zip(stages, schedule))
            unit_lines += len(signs.proof.steps)
            count += 9
        m = dual_rail_matching(3, bits, opposite)
        perfect = any(all(bits[3*i+j] for i,j in enumerate(p)) for p in permutations(range(3)))
        assert len({i for i,_ in m}) == len(m) == len({j for _,j in m})
        assert all(bits[3*i+j] for i,j in m) and (len(m)==3) == perfect
        graph_cases[perfect] += 1
    return count, unit_lines, dict(graph_cases)


def small_closure(rows, width, weak):
    variables = {abs(lit) for row in rows for lit in row}
    known = set(map(frozenset, rows))
    while True:
        new = set()
        for a, b in combinations(known, 2):
            pivots = a & {-lit for lit in b}
            if len(pivots) == 1:
                p, = pivots
                row = (a-{p}) | (b-{-p})
                if len(row) <= width:
                    new.add(row)
        if weak:
            for a in known:
                if len(a) < width:
                    for v in variables - {abs(lit) for lit in a}:
                        new.update((a|{v}, a|{-v}))
        if new <= known:
            return known
        known |= new


def raw_axiom_observations():
    host = public_host(8)
    sizes = []
    for edge_index in range(len(host.permissions)):
        boards = []
        for value in (0, 1):
            allowed = [1]*len(host.permissions)
            allowed[edge_index] = value
            packet = list(host.printed_permissions(allowed))[8*edge_index:8*(edge_index+1)]
            boards.append(set(map(frozenset, packet)))
        denied, enabled = boards
        permissive, = enabled-denied
        assert permissive not in denied
        # The enabled clause itself follows by two pure width-three resolutions.
        private = len(host.fields) + 3*edge_index + 1
        a, b, c = range(private, private+3)
        z = host.permissions[edge_index]
        assert all(frozenset(row) in denied for row in ((-z, a, b), (-a, b, c), (-a, b, -c)))
        first = (frozenset((-z, a, b))-{a}) | (frozenset((-a, b, c))-{-a})
        assert (first-{c}) | (frozenset((-a, b, -c))-{-c}) == permissive
        full = small_closure(denied, 3, True)
        assert full == small_closure(denied|{permissive}, 3, True)
        assert small_closure(enabled, 3, True) <= full
        pure = small_closure(denied, 3, False)
        assert pure == small_closure(denied|{permissive}, 3, False)
        sizes.append((len(full), len(small_closure(enabled, 3, True)), len(pure)))
    assert len(set(sizes)) == 1
    return len(sizes), sizes[0]


def native_inputs():
    host = public_host(8)
    original = frozenset(PATH)
    cycle = original | {(0, 5)}
    cases = [original, *(original-{e} for e in PATH), cycle]
    path_bits = tuple(int(e in cycle) for e in CROSS)
    # Delete an actually returned cycle edge. The other matching still exists.
    opposite, _, _ = run_inverter(path_bits, (1,)*4, 11)
    first, *_ = dual_rail_matching(3, path_bits, opposite)
    cases.append(cycle-{(first[0], first[1]+3)})
    totals = Counter()
    receipts = []
    cycle_matches = []
    for k, missing in enumerate(cases):
        rows = native_stream(host, missing, proof_order=True)
        data = NumberedCliqueInput(rows)
        enabled, required = read_packets(rows, host)
        cliques = [vs for vs in combinations(range(8), 4) if set(combinations(vs, 2)) <= enabled]
        baseline = None
        receipt = []
        for budget in ((1,)*4, (9,)):
            result = numbered_instruction_result(rows, budget)
            assert result.missing == tuple(int(e in missing) for e in CROSS)
            validate_units(result.signs)
            assert bool(cliques) == (result.proof is None)
            if result.proof is None:
                assert result.clique in cliques
                assert all(any(result.word[abs(v)] == (v>0) for v in row) for row in rows)
                totals["native clauses on complete words"] += len(rows)
                identity = (result.clique, result.word)
                receipt.append((len(cliques), result.clique))
            else:
                cert = result.proof
                roots = [cert.root, *(line for _, _, line in result.signs.events)]
                used, real, _ = check_native_proof(data, cert.proof, roots, cert.definitions,
                                                   cert.truth, lambda lit: lit)
                assert used == len(cert.proof.steps)
                conclusion, last = restricted_trace(cert.proof, cert.root, ())
                leaves, steps = proof_leaves(replace(cert, proof=conclusion, root=last), rows)
                reported = {(a, b+3) for a,b in result.matching}
                full = {e for e in missing if required[e] <= leaves}
                assert full == reported and len(full) == 3
                assert len(set.union(*(required[e] for e in full))) == 21
                totals["reachable physical proof axioms"] += real
                totals["checked proof and feedback lines"] += used
                assert steps <= used
                identity = (reported, leaves)
                receipt.append((used, real, len(cert.definitions)))
                if k >= len(cases)-2 and len(budget)>1:
                    cycle_matches.append(reported)
            if baseline is None:
                baseline = identity
            else:
                assert baseline == identity
        receipts.append((k, receipt))
        print("shared input and two schedules", k, receipt, flush=True)
    assert len(cycle_matches) == 2 and cycle_matches[0].isdisjoint(cycle_matches[1])
    return dict(totals)


if __name__ == "__main__":
    print("Schedules, infeasible clocks and decoded bits", schedules(), flush=True)
    print("Four literal sign schedules on nine sites", nine_sites(), flush=True)
    print("Original pin rows and normalized observations", raw_axiom_observations(), flush=True)
    print("Native words and measured proof costs", native_inputs(), flush=True)
