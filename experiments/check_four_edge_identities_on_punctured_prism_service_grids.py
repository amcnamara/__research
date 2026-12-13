"""Four-leg ladder tables before and after an internal choice, plus an independent row sweep."""

from collections import defaultdict
from fractions import Fraction

import networkx as nx

from check_boundary_first_sampling_on_measured_prism_ladders import JOINT, MARKS, PORTS, typed
from check_long_reused_checks_on_planar_prism_matching_grids import skeleton
from joining_planar_prism_matching_regions_at_recovered_edge_cuts import small_cuts
from learning_pfaffian_signs_on_actual_matchings import perfect_matchings
from recovering_many_planar_matching_attachments_from_prism_parity_rows import keys
from recovering_three_edge_matching_attachments_on_numbered_prism_shores import three_shores
from unranking_four_edge_prism_matchings_before_private_edge_pins import EVEN, FourShore, defect


def configurations(g, corners):
    for s in EVEN:
        used = {v for j, v in enumerate(corners) if s >> j & 1}
        order = sorted(set(g)-used)
        keep = [e for e in keys(g) if not used.intersection(e)]
        edges = [(order.index(a), order.index(b)) for a, b in keep]
        for m in perfect_matchings(len(order), edges):
            yield s, {e for j, e in enumerate(keep) if m >> j & 1}


def direct():
    ladder = nx.ladder_graph(4)
    words = list(configurations(ladder, PORTS))
    assert len(words) == 15
    marks = set(MARKS)
    labels = {(len(m & marks) % 2, int(JOINT in m)) for s, m in words if s == 0}
    assert len(labels) == 4
    assert set().union(*(m for s, m in words if not s and not len(m & marks) % 2)) == set(keys(ladder))
    square = list(configurations(nx.cycle_graph(4), range(4)))
    data = {}
    for required in (0, 1):
        base = {s: sum(1 for t, m in square if t == s and len(m-{(0, 1)}) % 2 == required) for s in EVEN}
        assert abs(defect(base)) == 1
        for z in (0, 1):
            group = [(s, m) for s, m in words if len(m & marks) % 2 == required]
            for pin in (None, 0, 1):
                table = {s: sum(-1 if z and JOINT in m else 1 for t, m in group if s == t
                                and (pin is None or int((2, 6) in m) == pin)) for s in EVEN}
                if pin is None:
                    assert defect(table) == 0
                    data[required, z] = table
                else:
                    assert defect(table) == (1 if required ^ pin else -1)
            print("private, character, weights, off/on defects", required, z,
                  list(data[required, z].values()), (-1, 1) if not required else (1, -1))
    return data, {s: sum(1 for t, _ in square if s == t) for s in EVEN}


def fixture(t):
    assert t >= 6 and t % 2 == 0
    base, rings = skeleton(t)
    g = nx.Graph()
    blocks, location = [], {}
    boundary = {}
    for (i, j), ring in rings.items():
        first = len(g)
        if i == 1 and 0 < j < t-1:
            location[i, j] = len(blocks)
            blocks.append({x: first+x for x in range(8)})
            g.add_edges_from((first+a, first+b) for a, b in nx.ladder_graph(4).edges)
            ports = PORTS
        else:
            nx.add_cycle(g, range(first, first+4))
            ports = range(4)
        for u, v in zip(ring, ports, strict=True):
            boundary[u] = first+v
    for a, b in base.edges:
        if a//4 != b//4:
            g.add_edge(boundary[a], boundary[b])
    assert len(small_cuts(g)) == 2 and not list(three_shores(g))
    assert nx.check_planarity(g)[0]
    return g, blocks, location


def sweep(t, location, data, square, y, z):
    """Contract true terminal tables one square at a time, with paired perimeter bits."""
    current = {(a, 0, 0): 1 for a in range(1 << t)
               if all((a >> i & 3) in (0, 3) for i in range(0, t, 2))}
    for i in range(t):
        for j in range(t):
            nxt = defaultdict(int)
            table = square if (i, j) not in location else data[y if location[i, j] == 0 else 0, z]
            for (row, left, right), count in current.items():
                for state, weight in table.items():
                    if not weight or (row >> j & 1) != (state & 1):
                        continue
                    west, east = state >> 3 & 1, state >> 1 & 1
                    if j == 0:
                        if i % 2 and left & 1 != west:
                            continue
                        save = 0 if i % 2 else west
                    else:
                        if left >> 1 != west:
                            continue
                        save = left & 1
                    if j == t-1:
                        if i % 2 and right != east:
                            continue
                        r = 0 if i % 2 else east
                    else:
                        save += 2*east
                        r = right
                    new = (row & ~(1 << j)) | ((state >> 2 & 1) << j)
                    nxt[new, save, r] += count*weight
            current = nxt
    return sum(count for (row, _, _), count in current.items()
               if all((row >> i & 3) in (0, 3) for i in range(0, t, 2)))


def check():
    data, square = direct()
    for t in (6, 8):
        g, blocks, location = fixture(t)
        law, old, rows = typed(g, blocks, 0)
        weights = []
        for y in (0, 1):
            x = old if not y else old ^ ((1 << law.n)-1)
            s = FourShore(law, x, rows, limit=2)
            model = s.join
            assert model.price == 2 and model.width == 1 and s.rank == t-1
            assert len(model.cells) == t-2 and all(c.rank == 1 for c in model.cells)
            assert all(len(c.part.inside) == 8 for c in model.cells)
            transforms = [sweep(t, location, data, square, y, z) for z in (0, 1)]
            assert sum(transforms) == 2*model.count
            assert s.constant == 3**(len(law.ends)-len(g))
            weights.append(s.mass())
            states, need, local, right = model.conditional(set())
            assert not any(states) and right[0][need] > 0
            assert all(min(w) > 0 for w in local)
            print("grid, shore, vertices, recovered cells, price, measured rank, weight",
                  t, y, len(s.graph), len(model.cells), model.price, s.rank, weights[-1])
        _, _, flipped = typed(g, blocks, 1)
        assert sum(a != b for a, b in zip(rows, flipped, strict=True)) == 1
        assert all(a[:2] == b[:2] for a, b in zip(rows, flipped, strict=True))
        if t == 6:
            assert FourShore(law, old, flipped, limit=2).mass() == weights[1]
        print("first phase probability", float(Fraction(weights[1], sum(weights))))


if __name__ == "__main__":
    check()
