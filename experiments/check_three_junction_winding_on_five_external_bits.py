"""Independent cone, raw report, joint restoration and graph checks on the three-junction family."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from random import Random

import networkx as nx

from check_affine_xor_path_evidence import direct_loss
from check_paired_winding_at_native_junctions import (
    BAD, contract, integer_h, minimum_word, ratio_floor, signature,
)
from check_sat_loss_at_five_row_junctions import print_native
from paired_winding_at_native_junctions import as_index, windable, winding_products
from three_junction_winding_on_five_external_bits import (
    ThreeJunctionWinding, five_cone, five_orbits, pinned_product_rows, printed_path,
    three_path_torus, windable_up_to_five,
)
from winding_at_signed_five_row_junctions import BITS, COLD, TRIPLES, floor_log2, signed_groups, thermal_table


def indexed_families():
    # Build the orbits directly by simultaneous flips of all three blocks before
    # identifying complementary words. This independently checks the LP columns.
    families = set()
    for a, b, c, d, e in permutations(range(5)):
        for x in range(32):
            orbit = set()
            for u, v, w in product(BITS, repeat=3):
                y = x ^ (u << a) ^ (v << b) ^ (v << c) ^ (w << d) ^ (w << e)
                orbit.add(min(y, y^31))
            families.add(tuple(sorted(orbit)))
    assert families == set(five_orbits()) and len(families) == 60
    assert Counter(i for ray in families for i in ray) == Counter({i: 15 for i in range(16)})
    for switch in range(32):
        def switched(ray):
            return tuple(sorted(min(x ^ switch, x ^ switch ^ 31) for x in ray))
        assert {switched(ray) for ray in families} == families
    return len(families)


def verify_cone(p):
    rays = five_orbits()
    weights, dual = five_cone(p)
    if weights is None:
        assert sum(a*b for a, b in zip(dual, p)) > 0
        assert all(sum(dual[i] for i in ray) <= 0 for ray in rays)
        return None
    assert all(w > 0 for w in weights.values())
    assert all(sum(w for j, w in weights.items() if i in rays[j]) == p[i] for i in range(16))
    return tuple(sorted(weights))


def basis_determinant(columns):
    rays = five_orbits()
    rows = [[F(i in rays[j]) for j in columns] for i in range(16)]
    determinant = F(1)
    for j in range(16):
        k = next(i for i in range(j, 16) if rows[i][j])
        if k != j:
            rows[j], rows[k] = rows[k], rows[j]
            determinant = -determinant
        pivot = rows[j][j]
        determinant *= pivot
        for i in range(j+1, 16):
            ratio = rows[i][j]/pivot
            rows[i] = [a-ratio*b for a,b in zip(rows[i], rows[j])]
    assert determinant.denominator == 1 and determinant != 0
    return int(determinant)


def cone_controls(rng):
    rays = five_orbits()
    feasible = infeasible = 0
    for _ in range(80):
        weights = [rng.randrange(12) if rng.randrange(5) == 0 else 0 for _ in rays]
        p = tuple(sum(x for x, ray in zip(weights, rays) if i in ray) for i in range(16))
        assert verify_cone(p) is not None
        feasible += 1
        random_p = tuple(rng.randrange(15) for _ in range(16))
        if verify_cone(random_p) is None:
            infeasible += 1
        else:
            feasible += 1
    for k in range(16):
        p = tuple(9 if i == k else 1 for i in range(16))
        assert verify_cone(p) is None
        infeasible += 1
    bad = (5,)+(2,)*30+(5,)
    for mask, ids in pinned_product_rows():
        row = [bad[i]*bad[i^mask] for i in ids]
        assert 2*max(row) < sum(row)
    assert not windable_up_to_five(bad)
    return feasible, infeasible, len(pinned_product_rows())


def independent_path(f, field):
    # Group by counts at the two outer pairs, using the unaltered Hamming weight function.
    v = [f[(1 << j)-1] for j in range(4)]
    return tuple(sum(field[u]*field[w]*v[a+b+u]*v[u+c+w]*v[w+d+e]
                     for u, w in product(BITS, repeat=2))
                 for a, b, c, d, e in product(BITS, repeat=5))


def native_controls():
    records, row_checks, pin_checks = [], 0, 0
    support = None
    for dec in BITS:
        h = integer_h(dec)
        assert all(max(F(a,b), F(b,a)) <= 1 << 256 for a, b in zip(h, h[1:]))
        rho = F(h[0]*h[1], h[2]*h[3])
        for g in (1, 9):
            f = tuple(a**g for a in signature(BAD, h))
            field = (rho.denominator**(3*g), rho.numerator**(3*g))
            gaps = []
            for v in (f, contract(f, f), contract(f, f, field=field)):
                largest = max(2*max(row)-sum(row) for row in winding_products(v))
                assert largest > 0
                gaps.append(ratio_floor(largest, sum(v)**2))
            assert min(gaps) >= -7001
            w = independent_path(f, field)
            for mask, indices in pinned_product_rows():
                p = [w[i]*w[i^mask] for i in indices]
                assert 2*max(p) < sum(p)
                row_checks += 1
            sectors = tuple(w[x]*w[x^31] for x in range(16))
            columns = verify_cone(sectors)
            assert len(columns) == 16
            if support is None:
                support = columns
            assert set(support) == set(columns)
            for u in BITS:
                remaining = tuple(sum(field[z]*f[4*u+2*(x>>2)+z]*f[4*z+(x&3)]
                                      for z in BITS) for x in range(8))
                assert windable(remaining)
                pin_checks += 2   # reflection exchanges the two ends of this path
            interactions = 0
            for i, j in combinations((1, 2, 4, 8, 16), 2):
                if any(w[x]*w[x^i^j] != w[x^i]*w[x^j] for x in range(32) if not x & (i|j)):
                    interactions += 1
            assert interactions == 10
            records.append((dec, g, gaps, interactions))
    return records, row_checks, pin_checks, support, basis_determinant(support)


def small_physical_controls(rng):
    restorations = counts = microscopic = raw_scores = 0
    log_bounds = []
    for dec, far in product(BITS, repeat=2):
        rows = printed_path((1, 2, 3, 4, 5), (6, 7), far)
        hs = thermal_table(dec)
        h = integer_h(dec)
        # Score the raw literal signs independently of the positive table assembly.
        raw = {}
        for word in product(BITS, repeat=7):
            histogram = Counter(sum(word[abs(l)-1] ^ (l < 0) for l in clause) for clause in rows)
            raw[word] = prod(h[j]**c for j, c in histogram.items())
            raw_scores += len(rows)
        log_parts = []
        for pins in ({}, {2: 1, 6: 1}, {4: 0, 6: 0, 7: 1}):
            model = ThreeJunctionWinding(tuple(tuple(reversed(row)) for row in reversed(rows)), dec, pins=pins)
            tile, = model.paths
            denominator = numerator = None
            for bits in product(BITS, repeat=7):
                if any(bits[v-1] != bit for v, bit in pins.items()):
                    continue
                word = dict(enumerate(bits, 1))
                outer = as_index(word[v] for v in tile.boundary)
                inner = as_index(word[v] for v in tile.internal)
                term = tile.terms[outer][inner]
                if denominator is None:
                    ratio = F(term, raw[bits])
                    numerator, denominator = ratio.numerator, ratio.denominator
                assert term*denominator == raw[bits]*numerator
                restorations += 1
            expected = sum(v for bits, v in raw.items() if all(bits[i-1] == b for i, b in pins.items()))
            expected *= (hs[0]/h[0])**len(rows)*(1 << (len(rows)+1))
            result = model.relative_partition(F(1,8), F(1,20), rng)
            assert result == expected
            log_parts.append(floor_log2(result))
            counts += 1
            full = model.sample_exact(rng)
            anchor, end, blocks = print_native(rows, dec)
            assert set(full) == set(range(1,end+1)) and all(full[v] == b for v,b in pins.items())
            old = direct_loss(rows, full)
            assert sum(direct_loss(block,full) for block in blocks) >= old >= 33*int(far)
            if not pins:
                assert (32*old < 3*len(rows)) == (not far)
            microscopic += 1
        log_bounds.append((dec, far, log_parts[0]))
    return restorations, counts, microscopic, raw_scores, log_bounds


def graph_controls(rng):
    checks = pairings = native_rows = 0
    for side in (6, 8, 10):
        yes, paths = three_path_torus(side, False)
        no, other_paths = three_path_torus(side, True)
        assert paths == other_paths
        gy, gn = signed_groups(yes), signed_groups(no)
        assert {s:sum(h.values()) for s,h in gy.items()} == {s:sum(h.values()) for s,h in gn.items()}
        endpoints = defaultdict(list)
        for scope in gy:
            for v in scope:
                endpoints[v].append(scope)
        graph = nx.Graph()
        graph.add_edges_from(endpoints.values())
        assert nx.is_connected(graph) and set(dict(graph.degree()).values()) == {3}
        assert len(graph) == 3*side**2 and len(endpoints) == 9*side**2//2
        for a,b in combinations(graph,2):
            overlap = set(graph[a]) & set(graph[b])
            assert len(overlap) <= 1 and not (b in graph[a] and overlap)
            checks += 1
        zero = dict.fromkeys(endpoints,0)
        assert direct_loss(yes,zero) == 0 and direct_loss(no,zero) == 33*side**2
        assert 32*direct_loss(no,zero) > 3*len(no) and len(no) == len(yes) == 297*side**2
        if side == 6:
            for rows, dec in product((yes,no),BITS):
                native_rows += minimum_word(rows, zero, dec)
        for _ in range(15):
            edges = list(graph.edges())
            rng.shuffle(edges)
            part = {}
            for a, b in edges:
                if a not in part and b not in part and rng.randrange(3):
                    part[a] = part[b] = frozenset((a,b))
            for a in graph:
                part.setdefault(a, frozenset((a,)))
            coarse = nx.Graph()
            for a, b in edges:
                if part[a] != part[b]:
                    assert not coarse.has_edge(part[a],part[b])
                    coarse.add_edge(part[a],part[b])
            remaining = set(coarse)
            selected = []
            while remaining:
                vertex = min(remaining, key=lambda v: tuple(sorted(v)))
                selected.append(vertex)
                remaining -= nx.single_source_shortest_path_length(coarse,vertex,cutoff=2).keys()
            assert len(selected)*34 >= 3*side**2
            pairings += 1
    return checks, pairings, native_rows


def growing_schedule(rng):
    # A pinned and an unpinned constructed torus use the same actual signed rows.
    rows, paths = three_path_torus(6, True)
    permuted = tuple(tuple(rng.sample(row,3)) for row in rng.sample(rows,len(rows)))
    model = ThreeJunctionWinding(permuted)
    assert {frozenset(p.internal) for p in model.paths} == {frozenset(p) for p in paths}
    assert len(model.boundary.sites) == 90
    size = model.boundary.schedule(F(1,8))[1].bit_length()
    pins = dict.fromkeys(model.boundary.sites, 0)
    del pins[model.boundary.sites[0]]
    pins[paths[0][0]] = 1
    reduced = ThreeJunctionWinding(permuted, paths=paths, pins=pins)
    full = reduced.sample_exact(rng)
    assert all(full[v] == b for v,b in pins.items())
    assert direct_loss(rows, full) >= 33*36
    return size, len(full), len(pins)


if __name__ == "__main__":
    gen = Random(47311)
    print("literal complementary orbits; positive, separated, proper-pin tests", indexed_families(), cone_controls(gen))
    print("native single/pair deficits, pinned rows, internal pins and common positive cone basis", native_controls())
    print("joint conditional weights, pinned counts, full draws, literal scores and unpinned log floors", small_physical_controls(gen))
    print("radius-two neighborhoods, partition packings and literal native rows", graph_controls(gen))
    print("unbounded-width schedule bits, pinned native names and supplied pins", growing_schedule(gen))
