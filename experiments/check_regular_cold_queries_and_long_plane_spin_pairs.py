"""Regular-basis costs, exact planar characters and a withheld long chord on actual stars."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from planar_cold_responses_on_hidden_sixty_site_stars import (
    NativePlanePairs, PlanePairLaw, pair, planar_omitted_probability,
)


def kernel_basis(rows):
    pivots, basis = {}, []
    for i, row in enumerate(rows):
        mask = 1 << i
        while row:
            top = row.bit_length()-1
            if top not in pivots:
                pivots[top] = row, mask
                break
            other, cycle = pivots[top]
            row, mask = row ^ other, mask ^ cycle
        if not row:
            basis.append(mask)
    return basis


def span(basis):
    words = [0]
    for b in basis:
        words += [x ^ b for x in words]
    return words


def image(rows, word):
    value = 0
    for i, row in enumerate(rows):
        if word >> i & 1:
            value ^= row
    return value


def sparse_puncturing(original, chart):
    basis = kernel_basis(chart)
    images = [image(original, word) for word in basis]
    sites = max((v.bit_length() for v in original), default=0)
    signatures = [sum(((v >> j) & 1) << i for i, v in enumerate(images)) for j in range(sites)]
    dependent = {word.bit_length()-1 for word in kernel_basis(signatures)}
    selected = [j for j in range(sites) if j not in dependent]
    gamma = len(selected)
    touched = sum(1 << j for j in selected)
    keep = [i for i, row in enumerate(original) if not row & touched]
    clean = [original[i] for i in keep]
    survivor = kernel_basis([chart[i] for i in keep])
    cap = max((sum(v >> j & 1 for v in original) for j in range(sites)), default=0)
    dropped = len(chart)-len(keep)
    assert dropped <= cap*gamma
    assert all(image(clean, word) == 0 for word in survivor)
    k = len(kernel_basis(original))
    common = len(basis)-gamma
    alpha = k-common
    assert k <= dropped + alpha + len(survivor)


def perturbed_bases(rng):
    count = 0
    for sites in range(4, 9):
        for _ in range(60):
            regular = [sum(1 << v for v in rng.sample(range(sites), 2)) for _ in range(sites+3)]
            rank = rng.randrange(3)
            change = span([rng.getrandbits(sites) for _ in range(rank)])
            altered = [x ^ rng.choice(change) for x in regular]
            sparse_puncturing(altered, regular)
            extra = rng.randrange(3)
            full = altered + [rng.getrandbits(sites) for _ in range(extra)]
            dependencies = kernel_basis(full)
            if not dependencies:
                continue
            distance = min(x.bit_count() for x in span(dependencies) if x)
            surrogate = kernel_basis(regular)
            length = sum(c.bit_count() for c in surrogate)
            # Disjoint groups of L+1 independent surrogate words each supply a true cycle.
            assert len(surrogate)//(rank+1)*distance <= length
            assert (len(dependencies)-extra-2*rank)*distance <= (rank+1)*length
            count += 1
    return count


def component_density(rng):
    """Recover every binary matroid component from the current fundamental circuits."""
    tests = 0
    for size in range(4, 11):
        for _ in range(35):
            forms = [rng.randrange(1, 1 << size) for _ in range(2*size)]
            fraction = Fraction(rng.randint(1, 7), 8)
            low = 0
            for p in range(len(forms)):
                circuits = kernel_basis(forms[:p+1])
                if not circuits or not circuits[-1] >> p:
                    continue
                part = 1 << p
                while True:
                    merged = part
                    for c in circuits:
                        if c & part:
                            merged |= c
                    if part == merged:
                        break
                    part = merged
                nullity = sum(bool(part & c) for c in circuits)
                if nullity < fraction*part.bit_count():
                    low += 1
            assert low <= fraction*len(forms)
            tests += 1
    return tests


def exact_planar_characters(rng):
    checked = 0
    for n in range(3, 9):
        graph = nx.cycle_graph(n)
        graph.add_edges_from((0, j) for j in range(2, n-1))
        edges = list(graph.edges)
        records = [(e, rng.randrange(2)) for e in edges for _ in range(rng.randrange(1, 4))]
        law = PlanePairLaw(edges, records, Fraction(2, 7), [n])
        words = list(product(range(2), repeat=n+1))
        weights = [prod(7 if x[a]^x[b] == s else 2 for (a, b), s in records) for x in words]
        assert law.mass() == sum(weights)
        for _ in range(12):
            terminals = rng.sample(range(n+1), rng.randrange(n+2))
            signed = sum(w*(-1)**sum(x[v] for v in terminals) for w, x in zip(weights, words, strict=True))
            assert signed == law.character_mass(terminals)
            checked += 1
        raw = [(2**a + 2**b, s) for (a, b), s in records]
        for a, b in ((0, n), (1, n-1)):
            assert planar_omitted_probability(raw, 2**a+2**b, Fraction(2, 7)) == law.marginal((a, b))
    assert planar_omitted_probability([], 0) == 0
    return checked


def truncated_cube(side):
    return truncated_box(side, side, side)


def truncated_box(length, width, height=1):
    limits = (length, width, height)
    if any(type(n) is not int or n < 1 for n in limits):
        raise ValueError("each box dimension must be a positive integer")
    squares = []
    for axis in range(3):
        others = [j for j in range(3) if j != axis]
        for which in (0, limits[axis]):
            for a in range(limits[others[0]]):
                for b in range(limits[others[1]]):
                    points = []
                    for da, db in ((0, 0), (1, 0), (1, 1), (0, 1)):
                        x = [0]*3
                        x[axis], x[others[0]], x[others[1]] = which, a+da, b+db
                        points.append(tuple(x))
                    squares.append(points)
    graph = nx.Graph()
    for square in squares:
        for j, u in enumerate(square):
            old, new = square[j-1], square[(j+1) % 4]
            graph.add_edge((u, old), (u, new))
            graph.add_edge((u, new), (new, u))
    s, t = (0, 0, height), (length, width, height)
    b, d = (0, 0, height-1), (length, width, height-1)
    removed = [((s, b), (b, s)), ((t, d), (d, t))]
    graph.remove_edges_from(removed)
    names = {p: i for i, p in enumerate(sorted(graph))}
    plane = nx.relabel_nodes(graph, names)
    nx.set_node_attributes(plane, {i:p[0] for p,i in names.items()}, "grid")
    marked, other = pair(names[s, b], names[t, d]), pair(names[b, s], names[d, t])
    defects = set()
    for x in range(length):
        for y in range(width):
            center = (x, y, 0)
            defects.add(pair(names[center, (x+1, y, 0)], names[center, (x, y+1, 0)]))
    assert len(defects) == length*width and all(plane.has_edge(*e) for e in defects)
    assert nx.check_planarity(plane)[0] and nx.shortest_path_length(plane, *marked) >= length+width
    complete = plane.copy()
    complete.add_edges_from([marked, other])
    assert set(dict(complete.degree()).values()) == {3}
    return plane, marked, other, defects


def printed_rows(plane, marked, other, defects, copies):
    if copies < 12 or copies % 2:
        raise ValueError("the three mixed types require an even multiplicity of at least twelve")
    ordinary = sorted(pair(u, v) for u, v in plane.edges)
    edges = ordinary + [marked, other]
    mixed = dict.fromkeys(defects, 2) | {marked: 6, other: 4}
    return printed_bundle_rows(edges, copies, mixed)


def printed_bundle_rows(edges, copies, mixed):
    """Emit the balanced sixty-site rows with the requested exceptional copy counts."""
    if copies < 4 or copies % 2 or any(n % 2 or not 0 <= n <= copies for n in mixed.values()):
        raise ValueError("balanced copy counts must be even and lie within the full multiplicity")
    count = len(edges)*copies
    def site(g, k):
        return count + 1 + 30*g + k
    rows = []
    for e, (u, v) in enumerate(edges):
        for c in range(copies):
            pivot = 1+e*copies+c
            flip = 1-2*(c % 2)
            for k in range(30):
                partner = 1-k if c >= copies-2 and k < 2 else k
                a = flip*site(u, k)
                if k == 0 and c >= mixed.get((u, v), 0):
                    a = -a
                rows.append((pivot if k < 15 else -pivot, a, -flip*site(v, partner)))
    return rows


def hidden_problem(rng, decorated, side):
    return hidden_geometry(rng, decorated, truncated_cube(side))


def hidden_geometry(rng, decorated, geometry):
    plane, marked, other, defects = geometry
    packs = print_native(printed_rows(plane, marked, other, defects, 12), decorated)[2]
    hidden, _ = transformed([clause for pack in packs for clause in pack], rng)
    reader = NativePlanePairs(hidden)
    groups = defaultdict(lambda: [[], []])
    site = {v:i for i, v in enumerate(reader.checks.sites)}
    masks = [sum(1 << site[abs(v)] for v in reader.checks.slots[p]) for p in reader.checks.pivots]
    counts = defaultdict(lambda: [0, 0])
    for slots in reader.checks.slots.values():
        for lit in slots:
            counts[abs(lit)][lit < 0] += 1
    assert {tuple(c) for c in counts.values()} == {(18, 18)}
    for i, edge in enumerate(reader.edges):
        groups[edge][(reader.target >> i) & 1].append(i)
    active, query = [], None
    for signs in groups.values():
        small, big = sorted(signs, key=len)
        if len(small) == 6:
            query = big[0]
        elif len(small) == 2:
            active.append(small[0])
        elif len(small) == 0:
            active.extend(big[:9])
        else:
            assert len(small) == 4
    assert query is not None and len(active) == 9*(plane.number_of_edges()-len(defects))+len(defects)
    rng.shuffle(active)
    return reader, active, query, masks, groups


def physical(rng, decorated, side=1):
    reader, active, query, masks, _ = hidden_problem(rng, decorated, side)
    law = reader.law(active)
    prob = planar_omitted_probability([(masks[i], (reader.target >> i) & 1) for i in active], masks[query])
    edge = reader.edges[query]
    assert prob == law.marginal(edge) and min(prob, 1-prob) < Fraction(1, 1000000)
    rhs = {reader.edges[i]: (reader.target >> i) & 1 for i in active}
    assert any(sum(rhs[pair(a, b)] for a, b in zip(cycle, cycle[1:]+cycle[:1])) % 2
               for cycle in nx.cycle_basis(law.graph))
    spins = law.sample(rng)
    result = reader.word(spins)
    assert result is not None and result[0] == 0 and set(result[1].values()) <= {0, 1}
    return (len(reader.printed), len(active), len(reader.bundles), nx.shortest_path_length(law.graph, *edge),
            float(min(prob, 1-prob)), result[0])


def larger_plane():
    graph, marked, _, defects = truncated_cube(2)
    edges = list(graph.edges)
    records = [(e, int(pair(*e) in defects)) for e in edges for _ in range(1 if pair(*e) in defects else 9)]
    law = PlanePairLaw(edges, records)
    p = law.marginal(marked)
    assert 0 < p < Fraction(1, 1000000)
    with_mark = graph.copy()
    with_mark.add_edge(*marked)
    return len(graph), len(edges), nx.shortest_path_length(graph, *marked), nx.check_planarity(with_mark)[0], float(p)


if __name__ == "__main__":
    rng = Random(172623)
    print("Perturbed bases and marked component density audits", perturbed_bases(rng), component_density(rng), flush=True)
    print("Exact multiple-terminal planar spin moments", exact_planar_characters(rng), flush=True)
    ratio = Fraction(14, 256**4)
    assert 80*ratio*(3-2*ratio)/(1-ratio)**2 < Fraction(1, 1000000)
    for side in (1, 2):
        for decorated in (False, True):
            print("Hidden print, prior rows, bundle count, omitted distance, minority probability and native cost",
                  physical(rng, decorated, side), flush=True)
    print("Larger plane, edges, omitted distance, marked planarity and minority probability", larger_plane(), flush=True)
