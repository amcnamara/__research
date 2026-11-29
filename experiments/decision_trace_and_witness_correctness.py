"""Actual resolution certificates for a complete verifier and an independently pinned decision trace."""

from itertools import product

from composed_degree_of_shared_boolean_gates import defining_rows
from interpolating_two_native_parity_computations import Proof


class InputProof(Proof):
    def __init__(self, rows):
        super().__init__((), ())
        self.inputs = {frozenset(row) for row in rows}
        self.used_inputs = {}

    def premise(self, row):
        clause = frozenset(row)
        assert clause in self.inputs
        if clause not in self.used_inputs:
            self.used_inputs[clause] = self.add(clause, "input")
        return self.used_inputs[clause]


def exhaustive_decision_circuit(scopes):
    """SAT on the supplied fixed unsigned scopes, with every literal sign an input bit."""
    n = max(max(scope) for scope in scopes)+1
    count = sum(map(len, scopes))
    gates = []

    def gate(parents, table):
        node = count+len(gates)
        gates.append((tuple(parents), table))
        return node

    def combine(nodes, table):
        saved = nodes[0]
        for incoming in nodes[1:]:
            saved = gate((saved, incoming), table)
        return saved

    candidates = []
    for x in range(1 << n):
        flags = []
        for i, scope in enumerate(scopes):
            assert len(scope) == 3
            forbidden = sum((1-(x >> v & 1)) << j for j, v in enumerate(scope))
            flags.append(gate(range(3*i, 3*i+3), 255 ^ (1 << forbidden)))
        candidates.append(combine(flags, 8))
    return gates, combine(candidates, 14)


def circuit_rows(offset, primary_count, gates):
    rows = []
    for i, (parents, table) in enumerate(gates, offset+primary_count):
        rows.extend(defining_rows(tuple(offset+v for v in parents), table, i))
    return rows


def printed_circuit(offset, primary_bits, gates):
    units = [(offset+i+1 if bit else -(offset+i+1),) for i, bit in enumerate(primary_bits)]
    return units+circuit_rows(offset, len(primary_bits), gates)


def strict_gap_comparator(clause_count):
    maximum_failed = (3*clause_count-1)//32
    gates = [((), 0), ((), 1)]
    zero, one = clause_count, clause_count+1
    previous = [one]*(maximum_failed+1)
    mux = sum((pattern >> (1+(pattern & 1)) & 1) << pattern for pattern in range(8))
    for i in range(clause_count):
        current = []
        for j in range(maximum_failed+1):
            current.append(clause_count+len(gates))
            gates.append(((i, zero if not j else previous[j-1], previous[j]), mux))
        previous = current
    return gates, previous[-1]


def propagate_gates(proof, actual, units, gates, offset=0):
    actual, units = list(actual), list(units)
    for parents, truth in gates:
        pattern = sum(actual[v] << j for j, v in enumerate(parents))
        bit = truth >> pattern & 1
        address = offset+len(actual)+1
        row = [-(offset+v+1) if actual[v] else offset+v+1 for v in parents]
        row.append(address if bit else -address)
        step = proof.premise(row)
        for v in dict.fromkeys(parents):
            pivot = offset+v+1
            step = (proof.resolve(units[v], step, pivot) if actual[v]
                    else proof.resolve(step, units[v], pivot))
        assert proof.steps[step].clause == {address if bit else -address}
        actual.append(bit)
        units.append(step)
    return actual, units


def recover_source_clause(proof, block, decorated):
    stride = 7 if decorated else 5
    plus = proof.premise(block[0])
    minus = proof.premise(block[1])
    anchor = block[0][0]
    for i in (1, 2):
        first, second = block[i*stride:i*stride+2]
        intermediate = first[0]
        plus = proof.resolve(proof.premise(first), plus, intermediate)
        minus = proof.resolve(minus, proof.premise(second), intermediate)
    final_vertex, pad = block[-4][1:]
    positive = proof.resolve(proof.premise(block[-4]), proof.premise(block[-2]), pad)
    negative = proof.resolve(proof.premise(block[-3]), proof.premise(block[-1]), pad)
    anchor_positive = proof.resolve(positive, plus, final_vertex)
    anchor_negative = proof.resolve(minus, negative, final_vertex)
    return proof.resolve(anchor_positive, anchor_negative, anchor)


def combine_corners(proof, leaves, sites):
    for i in reversed(range(len(sites))):
        leaves = {prefix: proof.resolve(leaves[prefix+(0,)], leaves[prefix+(1,)], sites[i])
                  for prefix in product(range(2), repeat=i)}
    return leaves[()]


def prove_scanner_pass(proof, old_count, clauses, clause_proofs, states, layers):
    incoming = old_count+1
    boundary = proof.premise((incoming,))
    for i, (clause, old_step) in enumerate(zip(clauses, clause_proofs)):
        leaves = {}
        sites = tuple(map(abs, clause))
        next_boundary = states[3*i+2][0]+1
        for bits in product(range(2), repeat=3):
            guard = [site if not b else -site for site, b in zip(sites, bits)]
            if all(b == int(l < 0) for b, l in zip(bits, clause)):
                leaves[bits] = proof.add((*guard, next_boundary), "weakening", (old_step,))
                continue
            state, coordinate, step = 0, incoming, boundary
            for j, bit in enumerate(bits):
                _, layer = layers[3*i+j]
                state = layer[state][1+bit]
                target = states[3*i+j][state]+1
                implication = proof.premise((-coordinate, guard[j], target))
                step = proof.resolve(step, implication, coordinate)
                coordinate = target
            assert coordinate == next_boundary
            leaves[bits] = step
        boundary = combine_corners(proof, leaves, sites)
        incoming = next_boundary
        assert proof.steps[boundary].clause == {incoming}
    return boundary


def prove_clause_flags(proof, flag_offset, clauses, clause_proofs):
    flags = []
    for i, (clause, old_step) in enumerate(zip(clauses, clause_proofs)):
        flag = flag_offset+i+1
        sites = tuple(map(abs, clause))
        leaves = {}
        for bits in product(range(2), repeat=3):
            guard = tuple(v if not b else -v for v, b in zip(sites, bits))
            row = (*guard, flag)
            leaves[bits] = (proof.add(row, "weakening", (old_step,)) if set(clause) == set(guard)
                            else proof.premise(row))
        flags.append(combine_corners(proof, leaves, sites))
    return flags
