"""Check one-sided gate certificates, shared bundles and a total clique-selector circuit."""

from itertools import combinations, product
from math import comb
from random import Random

from active_cut_certificates_on_clique_inputs import (
    Circuit, bundle_circuit, cut_circuit, graph_families, minimal_certificates,
    minimum_uniform_conflicts,
)
from check_residue_and_shared_inverters_on_clique_permissions import thresholds
from clique_permissions_on_a_three_occurrence_cover import PermissionHost, truth


def packed_inputs(n):
    universe = (1 << (1 << n))-1
    tables = []
    for i in range(n):
        run = 1 << i
        period = (1 << (2*run))-1
        tables.append((((1 << run)-1) << run) * (universe // period))
    return tables, universe


def certificate_checks():
    rng = Random(3033)
    agreements = completions = optima = 0
    for _ in range(65):
        n = 3
        circuit = Circuit(n)
        available = list(range(n))
        for _ in range(4):
            mixed = circuit.gate(rng.choice((8,14)), rng.sample(available, 2))
            neg = circuit.gate(1, (mixed,))
            available.extend((mixed, neg))
        output = circuit.fold(14, [circuit.gate(8, rng.sample(available, 2)) for _ in range(3)], 0)
        cut = [n+i for i,(table,parents) in enumerate(circuit.gates) if table == 1 and parents]
        skeleton, target = cut_circuit(circuit, output, cut)
        raw, universe = packed_inputs(n)
        evaluated = circuit.evaluate(raw, universe)
        all_wires, expanded = packed_inputs(skeleton.inputs)
        truth_table = skeleton.evaluate(all_wires, expanded)[target]

        def remainder(x, y):
            return (truth_table >> (x | y << n)) & 1

        pools = {0: [], 1: []}
        for x in range(1 << n):
            actual = sum(((evaluated[wire] >> x) & 1) << i for i,wire in enumerate(cut))
            label = (evaluated[output] >> x) & 1
            assert remainder(x, actual) == label
            choices = minimal_certificates(remainder, x, actual, len(cut), label)
            candidates = []
            for mask in range(1 << len(cut)):
                if mask & (~actual if label else actual):
                    continue
                if all(remainder(x,y) == label for y in range(1 << len(cut))
                       if (y & mask) == (mask if label else 0)):
                    candidates.append(mask)
                completions += 1 << (len(cut)-mask.bit_count())
            assert set(choices) == {b for b in candidates if not any(a != b and a & b == a for a in candidates)}
            pools[label].append(choices)
            agreements += 1
        if all(pools.values()):
            yes, no = pools[1][:3], pools[0][:3]
            for cap in range(len(cut)+1):
                values = (sum(bool(a & b) for a in chosen for b in denied)
                          for chosen in product(*yes) if all(a.bit_count() <= cap for a in chosen)
                          for denied in product(*no))
                assert minimum_uniform_conflicts(yes, no, cap) == min(values, default=None)
                optima += 1
        # Overlapping bundle patterns rebuild the exact OR of every active marker.
        width = len(cut)
        bundles = [rng.randrange(1 << width) for _ in range(4)]
        grouped, gate = bundle_circuit(skeleton, target, n, bundles)
        ports, cube = packed_inputs(grouped.inputs)
        rebuilt = grouped.evaluate(ports, cube)[gate]
        for x, flags in product(range(1 << n), range(1 << len(bundles))):
            active = 0
            for i,bundle in enumerate(bundles):
                if flags >> i & 1:
                    active |= bundle
            assert (rebuilt >> (x | flags << n)) & 1 == remainder(x, active)
    return agreements, completions, optima, 65*128


def total_wrapper(n, k):
    edges = tuple(combinations(range(n), 2))
    number = dict(zip(edges, range(len(edges))))
    circuit = Circuit(len(edges))
    conjunction = lambda nodes: circuit.fold(8, nodes, 1)
    disjunction = lambda nodes: circuit.fold(14, nodes, 0)
    negate = lambda a: circuit.gate(1, (a,))
    edge_count = thresholds(circuit, range(len(edges)))
    incident = [disjunction(i for i,e in enumerate(edges) if v in e) for v in range(n)]
    active = thresholds(circuit, incident)
    b = comb(k, 2)
    thin = negate(edge_count[b+1])
    clique_graph = conjunction((edge_count[b], thin, active[k], negate(active[k+1])))
    equivalent = {(a,b): negate(i) for (a,b),i in number.items()}
    transitive = []
    for a,b,c in combinations(range(n), 3):
        triangle = [equivalent[a,b], equivalent[a,c], equivalent[b,c]]
        for i in range(3):
            transitive.append(disjunction((triangle[i], negate(triangle[(i+1)%3]),
                                           negate(triangle[(i+2)%3]))))
    new_classes = [conjunction(number[j,i] for j in range(i)) for i in range(n)]
    classes = thresholds(circuit, new_classes)
    color_graph = conjunction((*transitive, classes[k-1], negate(classes[k])))
    recognized = disjunction((clique_graph, color_graph))
    outside = negate(recognized)
    fallback = disjunction(conjunction(number[a,b] for a,b in combinations(vertices, 2))
                           for vertices in combinations(range(n), k))
    output = disjunction((conjunction((recognized, thin)), conjunction((outside, fallback))))
    return circuit, output, (recognized, outside, thin), fallback


def wrapper_checks():
    n, k = 6, 3
    yes, no = graph_families(n, k)
    cube = (1 << comb(n,2))-1
    assert all((cube ^ u).bit_count() == 12 for u in yes)
    assert all(v & ~u and u.bit_count() < v.bit_count() for u,v in product(yes,no))
    circuit, output, cut, fallback = total_wrapper(n, k)
    coords, universe = packed_inputs(circuit.inputs)
    real = circuit.evaluate(coords, universe)
    assert real[cut[0]] == sum(1 << x for x in yes+no)
    assert real[output] == real[fallback]
    assert all((real[output] >> x & 1) == any(u & ~x == 0 for u in yes) for x in range(cube+1))
    skeleton, target = cut_circuit(circuit, output, cut)
    clamped = {}
    for y in range(1 << len(cut)):
        inputs = coords + [universe if y >> i & 1 else 0 for i in range(len(cut))]
        clamped[y] = skeleton.evaluate(inputs, universe)[target]

    def remainder(x, y):
        return clamped[y] >> x & 1

    policies = []
    for graphs, label in ((yes, 1), (no, 0)):
        group = []
        for x in graphs:
            actual = sum((real[v] >> x & 1) << i for i,v in enumerate(cut))
            choices = minimal_certificates(remainder, x, actual, len(cut), label)
            assert all(mask & 4 for mask in choices)
            group.append(choices)
        policies.append(group)
    assert all(a & b for pos in policies[0] for neg in policies[1] for a,b in product(pos,neg))
    return cube+1, len(circuit.gates), len(yes)*len(no)


def genuine_bundle():
    yes, no = graph_families(7, 3)
    exceptions = no[:3]
    # A proper supergraph of a maximal bipartite graph contains a triangle.
    for v in exceptions:
        assert all(any(u & ~(v | (1 << i)) == 0 for u in yes)
                   for i in range(21) if not v >> i & 1)
    def remainder(x, y):
        return int(y == 7 and any(term & ~x == 0 for term in yes+exceptions))

    P = [minimal_certificates(remainder, u, 7, 3, 1) for u in yes]
    N = [minimal_certificates(remainder, v, sum(int(v != h) << i for i,h in enumerate(exceptions)), 3, 0)
         for v in no]
    assert all(pool == (7,) for pool in P)
    assert minimum_uniform_conflicts(P,N,2) is None
    assert minimum_uniform_conflicts(P,N,3) == len(yes)*len(exceptions)
    assert len(no) == 63 and 16*len(exceptions) < len(no)
    return len(yes), len(no), len(yes)*len(exceptions), len(yes)*len(no)


def physical_controls():
    host = PermissionHost(6, 3)
    yes, no = graph_families(6, 3)
    maximum = len(host.network.edges)
    signals = comparisons = rows = 0
    for mask in yes+no:
        graph = [(mask >> i) & 1 for i in range(maximum)]
        pins = list(host.printed_permissions(graph))
        assert all((pins[8*i+7][1] < 0) == bool(graph[i]) for i in range(maximum))
        assert (sum(graph) <= 3) == (mask in yes)
        signals += maximum
        for u in yes:
            columns = [p for i,p in enumerate(host.permissions) if u >> i & 1]
            denied = {-row[0] for row in pins[7::8] if row[1] > 0}
            assert (not denied.intersection(columns)) == (u & ~mask == 0)
            comparisons += 1
    for chosen in ((1,2,3), (3,5,6)):
        word = host.lift(chosen)
        graph = [int(a in chosen and b in chosen) for a,b in host.network.edges]
        word.extend([0] * (3*maximum))
        for table in (host.clauses, list(host.printed_permissions(graph))):
            assert all(any(truth(word, v) for v in clause) for clause in table)
            rows += len(table)
    return signals, comparisons, rows


if __name__ == "__main__":
    print("actual outputs, clamped completions, optimum comparisons, bundle substitutions",
          certificate_checks(), flush=True)
    print("total graph decisions, shared gates, mandatory conflicts", wrapper_checks(), flush=True)
    print("genuine exceptions: positives, negatives, charged pairs, all pairs", genuine_bundle(), flush=True)
    print("literal signs, permitted clique tests, full physical rows", physical_controls())
