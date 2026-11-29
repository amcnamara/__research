"""Check local basis orbits, every matching coefficient, planar lifts and killed clone pairs."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import prod
from random import Random

import networkx as nx

from average_and_pointwise_projective_support import registered_prime
from check_input_pivots_for_projective_witness_tensors import forbid, literal_test, scramble
from check_signed_degree_factor_prediction import packet
from counting_witnesses_from_prime_field_scores import padding_score
from projective_edge_bases_for_planar_packets import (
    basis_representatives, parity_signature, parity_words, planar_core_score, planar_padded_score,
    projective_points, transformed_edge_parity,
)
from signed_degree_factor_prediction import UnsupportedPackets
from typical_projective_scores_of_three_cnf import bounded_occurrence_core, ternary_padded_formula


def check_bases():
    results = []
    equality = [(0, 0, 0), (1, 1, 1)]
    exact_one = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for p in (3, 5, 7):
        frames = basis_representatives(p)
        points = projective_points(p)
        viable = []
        for words in (equality, exact_one):
            possible = [set(), set(), set()]
            for triple in product(frames, repeat=3):
                if parity_signature(triple, words, p):
                    for local, a in zip(possible, triple):
                        local.add(a)
            assert possible[0] == possible[1] == possible[2]
            viable.append(possible[0])
        eq, one = viable
        assert len(eq) == (p-1)//2 and len(one) == p
        assert all(all(a) for a in eq)
        assert all(not (a[0] and a[2]) for a in one)
        histogram = Counter()
        for a, b in product(frames, repeat=2):
            legal = {u for u in points if transformed_edge_parity(a, b, u, p)}
            histogram[len(legal)] += 1
            if a == b == (1, 0, 0, 1):
                assert len(legal) == len(points)
            else:
                assert len(legal) <= 2
            if a in eq and b in one:
                assert not legal and transformed_edge_parity(a, b, (0, 0), p)
        results.append((p, len(frames)**3, len(eq), len(one), sorted(histogram.items())))
    return results


def reference_score(rows, n, weights, p):
    names = range(1, n+1)
    return sum(prod(weights[i][bit] for i, bit in zip(names, bits))
               for bits in product((0, 1), repeat=n) if literal_test(rows, dict(zip(names, bits)))) % p


def check_packet_scores(rng):
    small = 0
    names = (1, 2, 3)
    for parity in (0, 1):
        plane = parity_words(3, parity)
        for mask in range(1, 16):
            valid = [w for i, w in enumerate(plane) if mask >> i & 1]
            rows = [forbid(names, sum(b << i for i, b in enumerate(w)))
                    for w in product((0, 1), repeat=3) if w not in valid]
            for u in product(projective_points(3), repeat=3):
                weights = dict(zip(names, u))
                assert planar_core_score(rows, names, weights, 3) == reference_score(rows, 3, weights, 3)
                small += 1
    controls = [[(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 5, 6)],
                [(1, 2, 3), (3, 4, 5), (5, 6, 7)]]
    for _ in range(180):
        scopes = rng.choice(controls)
        rows = []
        for scope in scopes:
            parity = rng.randrange(2)
            plane = parity_words(3, parity)
            valid = rng.sample(plane, rng.randrange(1, 5))
            rows += [forbid(scope, sum(b << i for i, b in enumerate(w)))
                     for w in product((0, 1), repeat=3) if w not in valid]
        n = max(max(s) for s in scopes)+1
        p = rng.choice((3, 5, 7, 29))
        weights = {i: rng.choice(projective_points(p)) for i in range(1, n+1)}
        assert planar_core_score(rows, weights, weights, p) == reference_score(rows, n, weights, p)
    # All five boundary activities enter the parity cap in the embedding order.
    rows = [r for s in controls[1] for r in packet(s, (1,))]
    weights = {i: (i, i+2) for i in range(1, 8)}
    assert planar_core_score(rows, weights, weights, 37) == reference_score(rows, 7, weights, 37)
    # A closed nonplanar residual graph and a planar graph with a noncofacial boundary.
    edges = list(nx.complete_bipartite_graph(3, 3).edges)
    rows = [r for v in range(6) for r in packet([e+1 for e, pair in enumerate(edges) if v in pair], (1,))]
    weights = {i+1: (1, 1) for i in range(len(edges))}
    for deleted in (set(), {5}):
        keep = [r for r in rows if not deleted or not all(5 in edges[abs(k)-1] for k in r)]
        try:
            planar_core_score(keep, weights, weights, 31)
        except UnsupportedPackets:
            pass
        else:
            raise AssertionError("expected the augmented K3,3 planarity test to fail")
    return small, 181


def decorated_cylinder(circumference, levels):
    ports, rings = {}, []
    for y in range(levels):
        for x in range(circumference):
            directions = [d for d in ("N", "E", "S", "W")
                          if (d != "N" or y > 0) and (d != "S" or y+1 < levels)]
            ring = []
            for d in directions:
                v = len(ports)
                ports[x, y, d] = v
                ring.append(v)
            rings.append(ring)
    edges = [pair for ring in rings for pair in zip(ring, ring[1:]+ring[:1])]
    internal = len(edges)
    for y in range(levels):
        for x in range(circumference):
            edges.append((ports[x, y, "E"], ports[(x+1) % circumference, y, "W"]))
            if y+1 < levels:
                edges.append((ports[x, y, "S"], ports[x, y+1, "N"]))
    n = len(ports)
    local = [[] for _ in range(n)]
    for e, (a, b) in enumerate(edges, 1):
        local[a].append(e)
        local[b].append(e)
    rows = [r for v, scope in enumerate(local) for r in packet(scope, (0, 2) if v else (2,))]
    return edges, internal, rows, len(rings[0])+1


def check_cylinders(rng):
    edges, internal, rows, _ = decorated_cylinder(3, 2)
    ids = {tuple(sorted(e)): 1 << i for i, e in enumerate(edges)}
    vectors = [sum(ids[tuple(sorted(pair))] for pair in zip(cycle, cycle[1:]+cycle[:1]))
               for cycle in nx.cycle_basis(nx.Graph(edges))]
    words = [0]
    for v in vectors:
        words += [x ^ v for x in words]
    groups = defaultdict(set)
    for w in words:
        if literal_test(rows, {i+1: w >> i & 1 for i in range(len(edges))}):
            groups[w >> internal].add(w % (1 << internal))
    assert len(groups) == 16 and sum(map(len, groups.values())) == 768
    assert len(set.union(*groups.values())) == 768
    results = []
    for h in (3, 4, 5):
        edges, _, rows, cancelled = decorated_cylinder(h, h)
        compiled, n, _ = bounded_occurrence_core(rows, len(edges))
        names = list(range(1, n+1))
        p = registered_prime(n)
        owner = next(abs(clone) for row, copies in zip(rows, compiled) for lit, clone in zip(row, copies)
                     if abs(lit) == cancelled)
        unit = {v: (1, 1) for v in names}
        signed, labels, _, signs = scramble(compiled, names, unit, rng)
        weights = {labels[v]: (1, 1) for v in names}
        expected = 3*pow(2, 2*h*h-h-1, p) % p
        assert planar_core_score(signed, weights, weights, p) == expected != 0
        weights[labels[owner]] = (1, p-1)[::signs[owner]]
        assert planar_core_score(signed, weights, weights, p) == 0
        results.append((h, n, p, expected, h*h-h+1))
    return results


def planar_mixed_controls():
    def panel(tag):
        return nx.Graph([((tag, 0, i), (tag, 1, (i+j) % 8)) for i in range(8) for j in (0, 1, 2)])

    base = nx.compose(panel(0), panel(1))
    a, b = (0, 0, 0), (1, 1, 0)
    left, right = sorted(base[a]), sorted(base[b])
    base.remove_nodes_from([a, b])
    hist = Counter()
    for order in permutations(right):
        g = base.copy()
        g.add_edges_from(zip(left, order))
        assert nx.is_connected(g) and nx.check_planarity(g)[0] and all(d == 3 for _, d in g.degree)
        sets = sorted(v for v in g if v[1] == 0)
        elements = sorted(v for v in g if v[1] == 1)
        covers = [set(chosen) for chosen in combinations(sets, 5)
                  if all(sum(neighbor in chosen for neighbor in g[v]) == 1 for v in elements)]
        hist[len(covers)] += 1
        edges = list(g.edges)
        scopes = {v: [i for i, pair in enumerate(edges, 1) if v in pair] for v in g}
        rows = [r for v in g for r in packet(scopes[v], (0, 3) if v in sets else (1,))]
        compiled, n, _ = bounded_occurrence_core(rows, len(edges))
        assert n == 141*15-3 and len(compiled) == 299*15-8
        if covers:
            word = {i: int(bool(covers[0].intersection(pair))) for i, pair in enumerate(edges, 1)}
            assert literal_test(rows, word)
        weights = {i: (1, 1) for i in range(1, n+1)}
        try:
            planar_core_score(compiled, weights, weights, registered_prime(n))
        except UnsupportedPackets:
            pass
        else:
            raise AssertionError("cubic equality cannot be a raw pure-parity packet")
    assert hist == {0: 2, 1: 4}
    return hist


def clone_masses():
    tested = 0
    for p in (3, 5, 7):
        for k in (1, 2, 3, 4):
            hist = Counter()
            for path in product(projective_points(p), repeat=k):
                a = prod(u for u, _ in path) % p
                b = prod(v for _, v in path) % p
                hist[a != 0, b != 0] += 1
                tested += 1
            assert hist[False, False] == (p+1)**k-2*p**k+(p-1)**k
            assert hist[True, True] == (p-1)**k
            assert hist[True, False] == hist[False, True] == p**k-(p-1)**k
    return tested


def full_prints(rng):
    n, prime = 3, registered_prime(3)
    total = (n+16)**3
    names = range(1, total+1)
    core = packet((1, 2, 3), (1,))
    printed = ternary_padded_formula(core, n, total, 1)
    signed, labels, _, signs = scramble(printed, names, {v: (1, 1) for v in names}, rng)
    pinned_tail = [(int(i % 2 == 0), int(i % 2 == 1)) for i in range(total-n-3)]+[(1, 0)]*3
    controls = [[(1, 1), (1, 1), (1, prime-2)], [(1, 1), (1, 1), (1, prime-1)],
                [(0, 1), (1, 0), (1, 0)], [(0, 1)]*3]
    points = projective_points(prime)
    output = []
    for i in range(12):
        raw = controls[i]+pinned_tail if i < 4 else [rng.choice(points) for _ in names]
        weights = {labels[v]: raw[v-1][::signs[v]] for v in names}
        got = planar_padded_score(signed, weights, prime)
        want = reference_score(core, n, dict(zip(names, raw)), prime)*padding_score(prime, raw[n:]) % prime
        assert got == want
        output.append(got)
    assert output[:4] == [0, 1, 1, 0]
    return total, prime, output


if __name__ == "__main__":
    rng = Random(291126)
    print("basis triples per tensor, feasible legs and pencil histograms", check_bases())
    print("single-packet exhaustive and signed network residues", check_packet_scores(rng))
    print("cylinder h, compiled sites, prime, unit residue, log2 cut rank", check_cylinders(rng))
    print("connected planar mixed splices by their exact cover counts", sorted(planar_mixed_controls().items()))
    print("physical clone tuples", clone_masses())
    print("full signed print residues", full_prints(rng))
