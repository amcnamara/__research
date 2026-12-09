"""Check side-information costs on the fixed half-clique permission family."""

from collections import Counter
from itertools import combinations, product
from math import comb, isqrt
from random import Random

import networkx as nx

from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from clique_permissions_on_a_three_occurrence_cover import PermissionHost, truth


def residue_projection(n, k, modulus):
    if not (2 <= k <= n and modulus >= 1):
        raise ValueError("invalid clique or modulus")
    old = list(combinations(range(n), 2))
    copies = (modulus - 1) * len(old)
    length = isqrt(4*copies)
    length += length*length < 4*copies
    half = max(3, k, n-k+length)
    active = n + half-k
    boundary = (active+2*half) // 2
    dummy_pairs = iter(product(range(active, boundary), range(boundary, 2*half)))
    slots = {edge: j for j, edge in enumerate(old)}
    for j in range(len(old)):
        for _ in range(modulus-1):
            slots[next(dummy_pairs)] = j
    # -2 is the joined-vertex constant one, -1 is zero.
    labels = [slots.get((u, v), -2 if n <= v < active else -1)
              for u, v in combinations(range(2*half), 2)]
    return half, labels


def program(labels, mask):
    return [int(v == -2) if v < 0 else mask >> v & 1 for v in labels]


def projection_checks():
    cases = near = 0
    for n in (2, 3, 4, 5):
        source_edges = tuple(combinations(range(n), 2))
        for k in range(2, n+1):
            for modulus in (1, 2, 3, 7):
                half, labels = residue_projection(n, k, modulus)
                assert Counter(v for v in labels if v >= 0) == {
                    j: modulus for j in range(len(source_edges))}
                target_edges = tuple(combinations(range(2*half), 2))
                old_cliques = [sum(1 << j for j, (a,b) in enumerate(source_edges) if a in c and b in c)
                               for c in combinations(range(n), k)]
                for mask in range(1 << len(source_edges)):
                    bits = program(labels, mask)
                    assert sum(bits) == labels.count(-2) + modulus*mask.bit_count()
                    graph = nx.Graph()
                    graph.add_nodes_from(range(2*half))
                    graph.add_edges_from(edge for edge, bit in zip(target_edges, bits) if bit)
                    assert any(len(c) >= half for c in nx.find_cliques(graph)) == any(
                        c & ~mask == 0 for c in old_cliques)
                    cases += 1
                for clique in old_cliques:
                    edge = clique & -clique
                    before, after = program(labels, clique), program(labels, clique ^ edge)
                    assert sum(before) - sum(after) == modulus
                    assert sum(a != b for a, b in zip(before, after)) == modulus
                    near += 1
    return cases, near


def thresholds(circuit, wires):
    """Wires 0..n+1 for the monotone predicates 'at least j' on this list."""
    sorted_wires = []
    for wire in wires:
        sorted_wires.append(wire)
        for j in range(len(sorted_wires)-1, 0, -1):
            pair = sorted_wires[j-1:j+1]
            sorted_wires[j-1:j+1] = [circuit.gate(14, pair), circuit.gate(8, pair)]
    return [circuit.gate(1, ()), *sorted_wires, circuit.gate(0, ())]


def layer_flags(circuit, events, weights):
    """Decode a promised ordered list of levels from its monotone thresholds."""
    intervals = [(0, len(weights), events[0])]
    while any(b-a > 1 for a,b,_ in intervals):
        tests = [circuit.gate(8, (flag, events[weights[(a+b)//2]]))
                 for a,b,flag in intervals if b-a > 1]
        upper = circuit.fold(14, tests, 0)
        lower = circuit.gate(1, (upper,))
        children = []
        for a,b,flag in intervals:
            if b-a == 1:
                children.append((a,b,flag))
            else:
                mid = (a+b)//2
                children.extend(((a,mid,circuit.gate(8, (flag,lower))),
                                 (mid,b,circuit.gate(8, (flag,upper)))))
        intervals = children
    return [flag for _, _, flag in intervals]


def layer_inverter(size, weights):
    if not weights or list(weights) != sorted(set(weights)) or not 0 <= weights[0] <= weights[-1] <= size:
        raise ValueError("expected a nonempty strictly increasing list of weights")
    circuit = Circuit(size)
    coords = list(range(size))
    events = thresholds(circuit, coords)
    flags = layer_flags(circuit, events, weights)
    outputs = []
    for i in coords:
        remainder = thresholds(circuit, coords[:i] + coords[i+1:])
        outputs.append(circuit.fold(14, (circuit.gate(8, (flag, remainder[w]))
                                         for w, flag in zip(weights, flags, strict=True)), 0))
    return circuit, outputs


def inversion_checks():
    rng = Random(3033)
    promises = comparisons = 0
    for n in range(1, 10):
        universe = (1 << (1 << n))-1
        coordinates = [sum(1 << w for w in range(1 << n) if w >> i & 1) for i in range(n)]
        menus = range(1, 1 << (n+1)) if n <= 6 else {rng.randrange(1, 1 << (n+1)) for _ in range(70)}
        for menu in menus:
            weights = [w for w in range(n+1) if menu >> w & 1]
            circuit, outputs = layer_inverter(n, weights)
            values = circuit.evaluate(coordinates, universe)
            scope = sum(1 << x for x in range(1 << n) if menu >> x.bit_count() & 1)
            assert sum(table == 1 and len(parents) == 1 for table,parents in circuit.gates) == (
                len(weights)-1).bit_length()
            allowed = {0: {0, 1}, 1: {1}, 2: {8, 14}}
            assert all(table in allowed[len(parents)] for table, parents in circuit.gates)
            for i,out in enumerate(outputs):
                assert not (values[out] ^ coordinates[i] ^ universe) & scope
            comparisons += n * scope.bit_count()
            promises += 1
    return promises, comparisons


def disclosures_and_domains():
    cases = height_tests = 0
    for n in range(1, 7):
        for r in range(1, min(4, n+1)+1):
            # Arbitrary public labels along a single maximal nested chain.
            for coloring in product(range(r), repeat=n+1):
                assert max(Counter(coloring).values()) >= (n+r)//r
                cases += 1
            residue = Counter(w % r for w in range(n+1))
            assert max(residue.values()) == n//r+1
    for domain in range(1, 1 << 8):
        words = [x for x in range(8) if domain >> x & 1]
        ranks = {}
        for x in words:
            ranks[x] = 1 + max((ranks[y] for y in words if y != x and y & ~x == 0), default=0)
        for x in words:
            for j in range(1, max(ranks.values())+1):
                assert any(ranks[y] >= j and y & ~x == 0 for y in words) == (ranks[x] >= j)
            for i in range(3):
                assert any(ranks[y] == ranks[x] and not y >> i & 1 and y & ~x == 0
                           for y in words) == (not x >> i & 1)
            height_tests += 1
    return cases, height_tests


def physical_residue():
    n, k, modulus = 3, 2, 2
    half, labels = residue_projection(n, k, modulus)
    host = PermissionHost(2*half, half)
    # Source edge (0,1), and all h-k universally joined vertices. Physical names start at one.
    selected = {1, 2, *range(n+1, n+half-k+1)}
    word = host.lift(selected)
    word.extend([0] * (3*len(labels)))
    assert all(any(truth(word, v) for v in row) for row in host.clauses)
    packets = [list(host.printed_permissions(program(labels, mask))) for mask in (1, 0)]
    assert [sum(not any(truth(word, v) for v in row) for row in packet) for packet in packets] == [0, 1]
    assert sum(a != b for a,b in zip(*packets)) == modulus
    return half, len(host.clauses), sum(map(len, packets)), len(host.fields)


if __name__ == "__main__":
    print("projected graphs and near deletions", projection_checks(), flush=True)
    print("layer inverters and verified output bits", inversion_checks(), flush=True)
    print("public chain labels and arbitrary-domain words", disclosures_and_domains(), flush=True)
    print("half clique, fixed physical rows, programmed rows, unpinned sites", physical_residue())
