"""Audit degree-four Gram proofs against circuit truth tables and signed degree-three controls."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_steiner_moments_for_reused_xor_gates import binary_projective_source, rhs
from degree_four_xor_rectangle_circuits import Rectangles, contradictory_dependency, verify_rectangle_proof
from steiner_moments_for_reused_xor_gates import SteinerMoments
from zero_loss_moments_on_the_printed_five_row_source import petersen_blocks


def signed(scopes, phases):
    return [tuple(v if i or phase < 0 else -v for i, v in enumerate(row))
            for row, phase in zip(scopes, phases, strict=True)]


def parity_dependencies():
    scopes = petersen_blocks()
    tested = 0
    for phases in product((-1, 1), repeat=len(scopes)):
        rows = signed(scopes, phases)
        assert [rhs(r) for r in rows] == list(phases)
        found = contradictory_dependency(rows)
        assert found == (list(range(10)) if phases.count(-1) % 2 else None)
        tested += 1
    rng = Random(589)
    for _ in range(160):
        rows = [tuple(rng.choice((-1, 1))*v for v in rng.sample(range(1, 8), 3)) for _ in range(8)]
        inconsistent = True
        for raw in range(1 << 7):
            if all((-1)**sum(raw >> (abs(v)-1) & 1 for v in r) == rhs(r) for r in rows):
                inconsistent = False
                break
        support = contradictory_dependency(rows)
        assert (support is not None) == inconsistent
        if support:
            degrees = Counter(abs(v) for k in support for v in rows[k])
            assert all(n % 2 == 0 for n in degrees.values())
            assert sum(rhs(rows[k]) < 0 for k in support) % 2 == 1
        tested += 1
    return tested


def exhaustive_wire_truth(circuit, scopes):
    count = 1 << circuit.sites
    ones = (1 << count)-1
    # One bit per actual raw assignment, with 1 representing a negative spin.
    wires = [0]
    for i in range(circuit.sites):
        step = 1 << i
        wires.append((((1 << step)-1) << step)*(ones//((1 << (2*step))-1)))
    for a, b in circuit.gates:
        wires.append(wires[a] ^ wires[b])
    for k, (a, b, c) in enumerate(scopes):
        output = circuit.read(circuit.row_base+k, 1)[0]
        assert wires[output] == wires[a] ^ wires[b] ^ wires[c]
    for h, v in circuit.nodes.values():
        assert wires[h] == wires[v]
    h, v = circuit.read(1, 1)
    assert wires[h] == wires[v] == 0
    return count*len(circuit.nodes)


def inspect(scopes, phases, n):
    circuit = Rectangles(scopes, n)
    proof = verify_rectangle_proof(circuit)
    f = SteinerMoments(n, zip(scopes, phases, strict=True))
    for a, b in circuit.gates:
        f.add_gate(a, b)
    h, v = circuit.read(1, 1)
    assert f.moment(h) == (-1)**phases.count(-1) and f.moment(v) == 1
    weights, depths = circuit.supports_and_depths()
    row_height = circuit.row_base.bit_length()-1
    col_height = circuit.col_base.bit_length()-1
    assert len(circuit.gates) <= 3*len(scopes)*(row_height+col_height+4)
    assert len(circuit.nodes) <= 3*len(scopes)*(row_height+1)*(col_height+1)
    assert max(depths) <= row_height+col_height
    assert all(weights[u] == weights[w] for u, w in circuit.nodes.values())
    fanout = Counter(v for pair in circuit.gates for v in pair)
    reused = sum(fanout[i] > 1 for i in range(n+1, len(weights)))
    return circuit, proof.counts, (len(scopes), len(circuit.gates), reused, max(depths),
                                   max(mask.bit_count() for mask in weights))


def finite_controls():
    rng = Random(29)
    totals = Counter()
    profiles = []
    for k in range(10):
        scopes = petersen_blocks()
        rng.shuffle(scopes)
        phases = [rng.choice((-1, 1)) for _ in scopes]
        if phases.count(-1) % 2 != k % 2:
            phases[0] *= -1
        circuit, counts, shape = inspect(scopes, phases, 15)
        totals.update(counts)
        totals["assignment/rectangle equalities"] += exhaustive_wire_truth(circuit, scopes)
        profiles.append(shape)
    # The explicit unsatisfiable ordinary instance has one row per projective triple.
    rows = binary_projective_source(6, 202)
    for _ in range(12):
        rng.shuffle(rows)
        indices = contradictory_dependency(rows)
        scopes = [tuple(map(abs, rows[k])) for k in indices]
        phases = [rhs(rows[k]) for k in indices]
        _, counts, shape = inspect(scopes, phases, 63)
        totals.update(counts)
        profiles.append(shape)
    return totals, profiles


def growing_prisms():
    rng = Random(81)
    profiles = []
    totals = Counter()
    for side in (6, 18, 72, 192):
        edges = [(h*side+i, h*side+((i+1) % side)) for h in range(2) for i in range(side)]
        edges += [(i, side+i) for i in range(side)]
        rng.shuffle(edges)
        incident = [[] for _ in range(2*side)]
        for name, (u, v) in enumerate(edges, 1):
            incident[u].append(name)
            incident[v].append(name)
        phases = [-1]+[1]*(2*side-1)
        assert contradictory_dependency(signed(incident, phases)) == list(range(len(incident)))
        _, counts, shape = inspect(incident, phases, len(edges))
        profiles.append(shape)
        totals.update(counts)
    return totals, profiles


def ordinary_law_controls():
    identities = coherent_atoms = 0
    for corner, raw in product(range(8), repeat=2):
        spins = [(-1)**((raw ^ corner) >> j & 1) for j in range(3)]
        fail = int(raw == corner)
        defect = int((raw ^ corner).bit_count() % 2 == 0)
        signed_pairs = sum(a*b for a, b in combinations(spins, 2))
        assert 8*fail == 2*defect + sum(spins) + signed_pairs
        identities += 1
    for r in (4, 10, 50, 1000):
        # All scalar cover inequalities at minimum contradictory weight r accept this budget.
        p = Fraction(1, r)
        for corner in range(8):
            law = {raw: (p if (raw ^ corner).bit_count() % 2 == 0 else 1-p)/4
                   for raw in range(8)}
            assert sum(law.values()) == 1 and r*law[corner] == Fraction(1, 4)
            for mask in (1, 2, 3, 4, 5, 6):
                assert sum(w*(-1)**((x & mask).bit_count()) for x, w in law.items()) == 0
            coherent_atoms += len(law)
    return identities, coherent_atoms


if __name__ == "__main__":
    print("Checked signed eliminations", parity_dependencies(), flush=True)
    totals, profiles = finite_controls()
    print("Finite literal truth and degree-four proofs", totals, flush=True)
    print("Finite dependency sizes", [p[0] for p in profiles], flush=True)
    totals, profiles = growing_prisms()
    print("Growing degree-four Gram steps", totals, flush=True)
    print("Rows, gates, reused gates, depth, maximum source support", profiles, flush=True)
    print("Ordinary row identities and scalar cover-control atoms", *ordinary_law_controls())
