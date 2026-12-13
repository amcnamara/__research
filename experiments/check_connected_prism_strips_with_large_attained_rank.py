"""Outer-grid count and tests against scrambled measurements with no supplied strip order."""

from functools import lru_cache, reduce
from operator import xor
from random import Random

import networkx as nx

from check_long_reused_checks_on_planar_prism_matching_grids import skeleton
from check_four_edge_identities_on_punctured_prism_service_grids import configurations, sweep
from check_pairing_two_failed_measurement_tables_in_a_single_strip import (
    JOINT, MARKS, double, parity, side as mask_sides, states,
)
from check_signed_two_use_matchings_on_both_prism_shores import rejected
from check_two_prism_taps_on_paired_strip_signatures import closed, strip, typed
from recovering_many_planar_matching_attachments_from_prism_parity_rows import keys
from recovering_measured_strips_of_joined_four_terminal_prism_matchings import (
    StripShore, plans, recover_strip,
)
from unranking_four_edge_prism_matchings_before_private_edge_pins import (
    EVEN, Exterior, FourShore, locate,
)


def grid(side, length):
    assert side % 2 == 0 and side >= 6 and length >= 2
    frame, rings = skeleton(side)
    graph, outside, halves = strip(length)
    boundary, contacts = {}, {}
    for site, ring in rings.items():
        if site == (2, 2):
            ports = outside
        else:
            ports = list(range(len(graph), len(graph)+4))
            nx.add_cycle(graph, ports)
        contacts[site] = tuple(ports)
        boundary.update(zip(ring, ports, strict=True))
    for a, b in frame.edges:
        if a//4 != b//4:
            graph.add_edge(boundary[a], boundary[b])
    assert nx.check_planarity(graph)[0]
    return graph, halves, contacts


def exterior(side):
    square = list(configurations(nx.cycle_graph(4), range(4)))
    weights = {s: sum(1 for t, _ in square if s == t) for s in EVEN}
    answer = []
    for u, v in ((11, 7), (1, 1)):
        table = dict(zip(EVEN, (2*u, 0, 0, u, 2*v, 0, 0, v), strict=True))
        answer.append(sweep(side, {(2, 2): 0}, {(0, 0): table}, weights, 0, 0))
    a, d = answer
    assert a >= 7*d > 0
    return a, d


def labels(graph, halves, y):
    marks = dict.fromkeys(keys(graph), 0)
    shared = 1 << len(halves)
    target = 0
    for i, local in enumerate(halves):
        kind = "R" if i % 2 else "L" if i else "B"
        for a, b in MARKS[kind]:
            marks[tuple(sorted((local[a], local[b])))] ^= 1 << i
        a, b = JOINT
        marks[tuple(sorted((local[a], local[b])))] ^= shared
        if kind != "L" or y:
            target ^= 1 << i
    return marks, target, 1+len(halves)


def change_basis(graph, halves, y, seed):
    marks, target, rank = labels(graph, halves, y)
    rng = Random(seed)
    permutation = dict(enumerate(rng.sample(list(graph), len(graph))))
    changes = [rng.sample(range(rank), 2) for _ in range(8*rank)]
    potentials = {v: rng.getrandbits(rank) for v in graph}

    def encode(value):
        for a, b in changes:
            value ^= (value >> a & 1) << b
        return value

    newmarks = {tuple(sorted((permutation[v], permutation[w]))):
                encode(x ^ potentials[v] ^ potentials[w]) for (v, w), x in marks.items()}
    rhs = encode(target ^ reduce(xor, potentials.values()))
    return nx.relabel_nodes(graph, permutation), newmarks, rhs, rank, permutation


def comparisons(graph, marks, rhs, rank, length):
    """Test the whole component at three and challenge every split below three."""
    assert "no recognized" in rejected(lambda: locate(graph, marks, rhs, rank, 3))
    priced = [(k, pieces, p, h) for k, pieces, p, h in plans(graph, marks, rhs, rank)]
    assert sum(k[3] == 5 and k[0] == 2 for k, *_ in priced) == 1
    for k, pieces, p, h in priced:
        if k[0] < 3:
            assert "identity" in rejected(lambda: Exterior(graph, pieces, p, h))
    assert "no passing" in rejected(lambda: recover_strip(graph, marks, rhs, rank, 2))
    key, solved = recover_strip(graph, marks, rhs, rank, 3)
    assert key == (3, -length, 10*length, 10)
    assert solved.width == 1 and all(c.rank == 2 for c in solved.cells)
    return solved

def link(a, b):
    return min(a, b), max(a, b)


def external_cycles(side, contacts):
    """Grid faces, paired perimeter links, and a pair of faces touching at the strip."""
    def face(i, j):
        a, b, c, d = (contacts[p] for p in [(i, j), (i, j+1), (i+1, j+1), (i+1, j)])
        return {link(a[1], b[3]), link(b[2], c[0]), link(c[3], d[1]), link(d[0], a[2])}
    yield set()
    for i in range(side-1):
        for j in range(side-1):
            yield face(i, j)
    yield face(1, 1) | face(2, 2)
    for j in range(0, side, 2):
        for i, d in [(0, 0), (side-1, 2)]:
            a, b = contacts[i, j], contacts[i, j+1]
            yield {link(a[d], b[d]), link(a[1], b[3])}
            a, b = contacts[j, i], contacts[j+1, i]
            yield {link(a[3-d], b[3-d]), link(a[2], b[0])}


def outside_fill(contacts, cycle, offset):
    out = set(cycle)
    used = {v for e in cycle for v in e}
    for site, c in contacts.items():
        if site == (2, 2):
            continue
        live = set(c)-used
        if len(live) == 2:
            out.add(link(*live))
        else:
            assert len(live) == 4
            out.update(link(c[j], c[(j+1) % 4]) for j in (offset, offset+2))
    return sum(1 << j for j, v in enumerate(contacts[2, 2]) if v in used), out


def selected_ports(left, right, bits):
    return {link(left[j+4], right[j]) for j in (0, 5) if bits & (1 << (j//5))}


def renamed(names, edges):
    return {link(names[a], names[b]) for a, b in edges}


def certify(side, graph, halves, contacts, y):
    """Actual fixed-target matchings cover every edge. Free matchings expose every local word."""
    marks, target, _ = labels(graph, halves, y)
    used = set()
    length = len(halves)//2
    menus = {}
    for i in range(length):
        names = halves[2*i:2*i+2]
        kind, aim = ("L", y) if i else ("B", 1)
        for s, a, b, bits in double(5):
            if parity(a, MARKS[kind]) != aim or parity(b, MARKS["R"]) != 1:
                continue
            z = int((JOINT in a) ^ (JOINT in b))
            word = renamed(names[0], a) | renamed(names[1], b) | selected_ports(*names, bits)
            menus.setdefault((i, s, z), []).append(word)

    def witness(m, pinned=True):
        assert len({v for e in m for v in e}) == len(graph) == 2*len(m)
        assert m <= marks.keys()
        if pinned:
            assert reduce(xor, (marks[e] for e in m), 0) == target
            used.update(m)

    def interior(outside, chosen, unusual=None):
        m = set(outside)
        for i in range(length):
            lo, hi = chosen[i:i+2]
            z = int(unusual is not None and unusual[0] in (i, (i+1) % length) and unusual[1])
            m |= unusual[2] if unusual is not None and unusual[0] == i else menus[i, 9*lo+6*hi, z][0]
            if hi and i+1 < length:
                m |= selected_ports(halves[2*i+1], halves[2*i+2], 3)
        witness(m)

    external = {}
    for cycle in external_cycles(side, contacts):
        for flip in (0, 1):
            s, out = outside_fill(contacts, cycle, flip)
            external.setdefault(s, out)
            if s in (0, 6, 9, 15):
                interior(out, [s & 1]+[0]*(length-1)+[s >> 1 & 1])
    for i in range(length):
        for z in (0, 1):
            for item in menus[i, 0, z]:
                interior(external[0], [0]*(length+1), (i, z, item))
        if i:
            chosen = [0]*(length+1)
            chosen[i] = 1
            interior(external[0], chosen)
    assert used == set(marks)

    profiles = states(5)
    full = 0
    arms = {mask_sides(s): m for s, m in profiles}
    for j in range(len(halves)):
        for s, m in profiles:
            lower, upper = mask_sides(s)
            boundaries = [0]*(len(halves)+1)
            if lower in (1, 2):
                boundaries = [lower if i % 2 == j % 2 else 3-lower for i in range(len(halves)+1)]
            boundaries[j:j+2] = lower, upper
            a, b = boundaries[0], boundaries[-1]
            word = set(external[(a & 1) | (a & 2) << 2 | b << 1])
            for i, names in enumerate(halves):
                lo, hi = boundaries[i:i+2]
                word |= renamed(names, m if i == j else arms[lo, hi])
                if i:
                    word |= selected_ports(halves[i-1], names, lo)
            witness(word, pinned=False)
            full += 1
    return len(used), full


def growing():
    for side in (6, 8):
        length = side
        graph, halves, contacts = grid(side, length)
        a, d = exterior(side)
        print("grid", side, "vertices", len(graph), "outer coefficients", a, d)
        previous = None
        counts = []
        for y in (0, 1):
            hit, local = certify(side, graph, halves, contacts, y)
            law, old, rows = typed(graph, halves, y, changed=length-1)
            if previous:
                assert sum(row != oldrow for row, oldrow in zip(rows, previous, strict=True)) == 1
            previous = rows
            run = StripShore(law, old, rows, limit=3)
            assert run.key == (3, -length, 10*length, 10) and run.rank == 2*length+1
            assert "no recognized" in rejected(lambda: FourShore(law, old, rows))
            g, tags, b, r, _ = change_basis(graph, halves, y, 447012+y)
            model = comparisons(g, tags, b, r, length)
            assert 2*run.join.count == 2*model.count == (28-y)**(length-1)*a + y*d
            assert run.mass() == model.count*3**(len(law.ends)-len(graph))
            counts.append(model.count)
            print("covered", y, hit, local, "price", run.key, run.rank, "count", model.count)
        assert 98*counts[1] <= 95*counts[0]


def indices():
    graph, halves = closed()
    for y, count, rung in ((0, 1022, 588), (1, 989, 564)):
        g, marks, b, rank, p = change_basis(graph, halves, y, 8606+y)
        model = comparisons(g, marks, b, rank, 2)
        assert model.count == count
        # Pure memoization for the census of all indices. The public sampler handles one.
        old = model.restricted
        cached = lru_cache(None)(old)
        model.restricted = lambda take, drop: cached(frozenset(take), frozenset(drop))
        for cell in model.cells:
            cell.unrank = lru_cache(None)(cell.unrank)
        outputs = set()
        hits = 0
        for k in range(count):
            m = model.unrank(k)
            assert len(m) == len(g) and all(m[w] == v and g.has_edge(v, w) for v, w in m.items())
            selected = frozenset(link(v, w) for v, w in m.items())
            assert reduce(xor, (marks[e] for e in selected)) == b
            outputs.add(selected)
            hits += m[p[halves[0][0]]] == p[halves[0][5]]
        assert hits == rung and len(outputs) == count
        print("indices", y, count, hits, cached.cache_info().misses)


if __name__ == "__main__":
    indices()
    growing()
