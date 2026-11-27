"""Exact spanning-tree/circuit controls for prescribed edges in plane cubic graphs."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import prod


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


class PlaneMap:
    """Face walks list their actual edge IDs, including each side of a digon."""

    def __init__(self, endpoints, faces):
        self.endpoints = tuple(endpoints)
        self.faces = tuple(tuple(f) for f in faces)
        self.vertices = sorted({u for pair in self.endpoints for u in pair})
        self.sides = defaultdict(list)
        for f, walk in enumerate(self.faces):
            assert len({v for v, _ in walk}) == len(walk) >= 2
            assert len({e for _, e in walk}) == len(walk)
            for i, (u, e) in enumerate(walk):
                v = walk[(i + 1) % len(walk)][0]
                assert edge(u, v) == self.endpoints[e]
                self.sides[e].append((f, u, v))
        for e in range(len(self.endpoints)):
            (f, u, v), (g, w, z) = self.sides[e]
            assert f != g and (u, v) == (z, w)
        assert len(self.vertices) - len(endpoints) + len(faces) == 2

    @classmethod
    def simple(cls, faces):
        ids = {}
        walks = []
        for face in faces:
            walk = []
            for i, u in enumerate(face):
                pair = edge(u, face[(i + 1) % len(face)])
                walk.append((u, ids.setdefault(pair, len(ids))))
            walks.append(walk)
        return cls(tuple(ids), walks)

    def corridor(self, copies):
        endpoints = [pair for pair in self.endpoints for _ in range(copies)]
        walks = [[] for _ in self.faces]
        for f, face in enumerate(self.faces):
            for v, e in face:
                side = 0 if self.sides[e][0][0] == f else copies - 1
                walks[f].append((v, copies * e + side))
        for e in range(len(self.endpoints)):
            _, u, v = self.sides[e][0]
            for i in range(copies - 1):
                a = copies * e + i
                walks.append([(v, a), (u, a + 1)])
        return PlaneMap(endpoints, walks)


def components(vertices, edges):
    parent = {v: v for v in vertices}

    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for v, w in edges:
        parent[root(v)] = root(w)
    return Counter(root(v) for v in parent)


class CubicGraph:
    """Every edge records the two incident dual sites for independent cut checks."""

    def __init__(self, rows):
        self.ends = []
        self.walls = []
        adjacency = defaultdict(list)
        for a, b, p, q in rows:
            self.ends.append(edge(a, b))
            self.walls.append(edge(p, q))
            adjacency[a].append(b)
            adjacency[b].append(a)
        self.vertices = tuple(adjacency)
        assert len(set(self.ends)) == len(self.ends)
        assert all(len(nbrs) == 3 for nbrs in adjacency.values())
        color = {self.vertices[0]: 0}
        todo = list(color)
        while todo:
            a = todo.pop()
            for b in adjacency[a]:
                if b not in color:
                    color[b] = 1 ^ color[a]
                    todo.append(b)
                assert color[b] != color[a]
        assert len(color) == len(adjacency)
        self.color = color
        # Check 3-connectivity directly in each finite physical graph. Removing
        # any one vertex must leave a connected graph with no articulation.
        for removed in self.vertices:
            seen, low = {}, {}
            start = next(v for v in self.vertices if v != removed)

            def visit(v, parent):
                seen[v] = low[v] = len(seen)
                children = 0
                for w in adjacency[v]:
                    if w == removed or w == parent:
                        continue
                    if w in seen:
                        low[v] = min(low[v], seen[w])
                    else:
                        children += 1
                        visit(w, v)
                        assert parent is None or low[w] < seen[v]
                        low[v] = min(low[v], low[w])
                assert parent is not None or children <= 1

            visit(start, None)
            assert len(seen) == len(self.vertices) - 1

    def cut(self, red):
        return frozenset(i for i, (a, b) in enumerate(self.walls) if (a in red) != (b in red))

    def circuit_count(self, used):
        links = [self.ends[i] for i in used]
        degree = Counter(v for pair in links for v in pair)
        assert set(degree) == set(self.vertices) and set(degree.values()) == {2}
        return len(components(self.vertices, links))

    def disks(self, matching):
        """Order the true cycles of the complement, independently of face labels."""
        by_site = defaultdict(list)
        for i, (a, b) in enumerate(self.ends):
            if i not in matching:
                by_site[a].append((i, b))
                by_site[b].append((i, a))
        assert all(len(row) == 2 for row in by_site.values())
        unused = set(by_site)
        disks = []
        while unused:
            start = site = min(unused)
            previous = None
            cycle = []
            while site in unused:
                unused.remove(site)
                link, nxt = next((e, u) for e, u in by_site[site] if e != previous)
                cycle.append(link)
                site, previous = nxt, link
            assert site == start and len(cycle) % 2 == 0
            disks.append((frozenset(cycle[::2]), frozenset(cycle[1::2])))
        return disks


def flags(k):
    rows = []
    for e, (u, v) in enumerate(k.endpoints):
        (f, _, _), (g, _, _) = k.sides[e]
        for w in (u, v):
            rows.append(((w, e, f), (w, e, g), ('R', w), ('E', e)))
        for side in (f, g):
            rows.append(((u, e, side), (v, e, side), ('E', e), ('F', side)))
    for f, face in enumerate(k.faces):
        for i, (u, e) in enumerate(face):
            other = face[i - 1][1]
            rows.append(((u, e, f), (u, other, f), ('R', u), ('F', f)))
    g = CubicGraph(rows)
    assert len(g.vertices) == 4 * len(k.endpoints)
    return g


def truncation(k):
    rows = []
    for e, (u, v) in enumerate(k.endpoints):
        (f, _, _), (g, _, _) = k.sides[e]
        rows.append(((u, e), (v, e), ('F', f), ('F', g)))
    for f, face in enumerate(k.faces):
        for i, (v, e) in enumerate(face):
            rows.append(((v, face[i - 1][1]), (v, e), ('R', v), ('F', f)))
    graph = CubicGraph(rows)
    assert len(graph.vertices) == 2 * len(k.endpoints)
    return graph


def tree_face_sets(k, eligible):
    """Spanning incidence stars, with all old vertices including isolated ones."""
    eligible = tuple(eligible)
    winners = set()
    for n in range(len(eligible) + 1):
        for selected in combinations(eligible, n):
            links = [(('R', v), ('F', f)) for f in selected for v, _ in k.faces[f]]
            sites = [('R', v) for v in k.vertices] + [('F', f) for f in selected]
            if len(links) == len(sites) - 1 and len(components(sites, links)) == 1:
                winners.add(selected)
    return winners


def enumerate_covers(g, matching, pins):
    assert len(matching) * 2 == len(g.vertices)
    degree = Counter(v for i in matching for v in g.ends[i])
    assert set(degree.values()) == {1} and len(degree) == len(g.vertices)
    disks = g.disks(matching)
    choices = []
    for a, b in disks:
        demanded = pins & (a | b)
        choices.append([choice for choice in (a, b) if demanded <= choice])
    histogram = Counter()
    hamilton = set()
    for setting in product(*choices):
        route = matching.union(*setting)
        loops = g.circuit_count(route)
        histogram[loops] += 1
        if loops == 1:
            hamilton.add(route)
    return histogram, hamilton, sorted(2 * len(a) for a, _ in disks)


def trees(k):
    found = []
    for selected in combinations(range(len(k.endpoints)), len(k.vertices) - 1):
        if len(components(k.vertices, (k.endpoints[e] for e in selected))) == 1:
            found.append(selected)
    return found


def pure_flags(k):
    graph = flags(k)
    matching = frozenset(i for i, (p, q) in enumerate(graph.walls) if {p[0], q[0]} == {'R', 'E'})
    hist, physical, disks = enumerate_covers(graph, matching, frozenset())
    expected = tree_face_sets(k, range(len(k.faces)))
    r = {('R', u) for u in k.vertices}
    assert physical == {graph.cut(r | {('F', f) for f in selected}) for selected in expected}
    assert disks == sorted(2 * len(walk) for walk in k.faces)
    for tree in trees(k):
        assert graph.circuit_count(graph.cut(r | {('E', e) for e in tree})) == 1
    return (len(graph.vertices), len(physical), dict(sorted(hist.items())))


def octagons(q):
    k = q.corridor(2)
    g = truncation(k)
    start = len(q.faces)
    matching = frozenset(i for i, wall in enumerate(g.walls)
                         if any(p[0] == 'R' for p in wall)
                         and any(p[0] == 'F' and p[1] >= start for p in wall))
    hist, physical, disks = enumerate_covers(g, matching, frozenset())
    assert disks == [8] * len(q.faces)
    r = {('R', v) for v in q.vertices}
    expected = tree_face_sets(q, range(len(q.faces)))
    assert physical == {g.cut(r | {('F', f) for f in fs}) for fs in expected}
    all_trees = trees(q)
    for tree in all_trees:
        route = g.cut(r | {('F', start + e) for e in tree})
        assert g.circuit_count(route) == 1
        assert len(matching - route) == 2 * len(tree)
    return len(g.vertices), dict(sorted(hist.items())), len(all_trees)


def corridor_flags(q, copies):
    k = q.corridor(copies)
    g = flags(k)
    start = len(q.faces)
    matching, extra, underlying = set(), set(), {}
    for i, wall in enumerate(g.walls):
        p = dict(wall)
        if 'R' in p and 'E' in p:
            matching.add(i)
            underlying[i] = p['E']
        if 'R' in p and 'F' in p and p['F'] >= start:
            e, j = divmod(p['F'] - start, copies - 1)
            if p['R'] == q.endpoints[e][j % 2]:
                extra.add(i)
    matching, extra = frozenset(matching), frozenset(extra)
    assert len(extra) == len(q.endpoints) * (copies - 1)
    requested = [g.ends[i] for i in matching | extra]
    degrees = Counter(v for ends in requested for v in ends)
    assert max(degrees.values()) == 2
    sizes = Counter(components(g.vertices, requested).values())
    assert sizes == {2: 2 * len(q.endpoints), 4: len(q.endpoints) * (copies - 1)}
    hist, physical, disks = enumerate_covers(g, matching, extra)
    assert disks == sorted(2 * len(f) for f in k.faces)
    r = {('R', u) for u in q.vertices}
    expected = tree_face_sets(q, range(len(q.faces)))
    assert physical == {g.cut(r | {('F', f) for f in faces}) for faces in expected}
    tree_list = trees(q)
    canonical = []
    # Directly score every physical canonical tour on C4; use one independent lift
    # of each downstairs tree on the cube to avoid millions of equivalent samples.
    for j, tree in enumerate(tree_list):
        choices = (product(range(copies), repeat=len(tree)) if len(q.vertices) == 4
                   else [tuple((j + t) % copies for t in range(len(tree)))])
        for chosen in choices:
            selected = {copies * e + c for e, c in zip(tree, chosen)}
            route = g.cut(r | {('E', c) for c in selected})
            assert extra <= route and g.circuit_count(route) == 1
            excluded = frozenset(i for i in matching if underlying[i] in selected)
            assert matching - route == excluded and len(excluded) == 2 * len(tree)
            canonical.append(excluded)
    assert len(set(canonical)) == len(canonical)
    total = len(tree_list) * copies ** (len(q.vertices) - 1)
    tested = 0
    minimum = {}
    if len(q.vertices) == 4:
        assert len(canonical) == total
        for count in range(copies):
            least = total
            for pins in combinations(matching, count):
                blocked = Counter(c // copies for c in {underlying[i] for i in pins})
                hits = sum(prod(copies - blocked[e] for e in tree) for tree in tree_list)
                observed = sum(not omitted.intersection(pins) for omitted in canonical)
                assert hits == observed and hits * copies >= total * (copies - count)
                least = min(least, hits)
                tested += 1
            minimum[count] = Fraction(least, total)
    else:
        for e in range(len(q.endpoints)):
            contain = sum(e in tree for tree in tree_list)
            assert Fraction(contain, len(tree_list)) == Fraction(7, 12)
    saturation = saturation_controls(q, copies, g, underlying, r, extra, tree_list)
    reduced = reduced_matching(q, copies, k, g, matching, tree_list)
    return (len(g.vertices), dict(sorted(sizes.items())), dict(sorted(hist.items())),
            total, len(canonical), tested, minimum, saturation, reduced)


def main():
    square = PlaneMap.simple([(0, 1, 2, 3), (0, 3, 2, 1)])
    tetra = PlaneMap.simple([(0, 1, 2), (0, 3, 1), (0, 2, 3), (1, 3, 2)])
    cube = PlaneMap.simple([(0, 3, 2, 1), (4, 5, 6, 7), (0, 1, 5, 4),
                            (1, 2, 6, 5), (2, 3, 7, 6), (3, 0, 4, 7)])
    for name, old in [('tetrahedron', tetra), ('cube', cube)]:
        print(name, 'radial matching subsets (masks, forests/physical tours by missing pins,',
              'perfect-match complement components)', radial_control(old))
    for name, graph in [('tetrahedron', tetra), ('C4', square), ('doubled C4', square.corridor(2))]:
        result = pure_flags(graph)
        assert bool(result[1]) == (name != 'tetrahedron')
        print(name, 'pure flags (sites, Hamilton, circuit histogram)', result)
    for name, k in [('tetrahedron', tetra), ('C4', square)]:
        g = flags(k)
        m = {i for i, (p, q) in enumerate(g.walls) if {p[0], q[0]} == {'R', 'E'}}
        print(name, 'flag 2-factor closure (pin sets, rigidity minimum)', pin_closure(g, m))
    small_trunc = truncation(square.corridor(2))
    m = {i for i, wall in enumerate(small_trunc.walls)
         if 'R' in dict(wall) and dict(wall).get('F', -1) >= len(square.faces)}
    print('C4 octagon 2-factor closure (pin sets, rigidity minimum)', pin_closure(small_trunc, m))
    for name, q in [('C4', square), ('cube', cube)]:
        result = octagons(q)
        assert bool(result[1].get(1)) == (name == 'C4')
        print(name, 'octagons (sites, circuit histogram, ordinary-tree routes)', result)
        for copies in (3, 4):
            result = corridor_flags(q, copies)
            assert bool(result[2].get(1)) == (name == 'C4')
            print(name, 'L', copies, '(sites, forced component sizes, circuits, canonical tours,',
                  'scored tours, pin sets, hit probabilities, saturation, (matching pins, covers, Hamilton, submasks))', result)


def saturation_controls(q, copies, graph, underlying, red, extra, tree_list):
    edge_count = len(q.endpoints)
    minimum_cut = edge_count
    failures = 0
    witness = None
    for saturated in range(1 << edge_count):
        kept = [e for e in range(edge_count) if not (saturated >> e) & 1]
        connected = len(components(q.vertices, (q.endpoints[e] for e in kept))) == 1
        available = any(all(not ((saturated >> e) & 1) for e in tree) for tree in tree_list)
        assert available == connected
        if connected:
            continue
        failures += 1
        if saturated.bit_count() < minimum_cut:
            minimum_cut, witness = saturated.bit_count(), saturated
    assert minimum_cut == (2 if len(q.vertices) == 4 else 3)
    assert witness is not None
    by_copy = {c: link for link, c in underlying.items()}
    cut_pins = {by_copy[c] for c in by_copy if (witness >> (c // copies)) & 1}
    assert len(cut_pins) == copies * minimum_cut
    for removed in cut_pins:
        demand = cut_pins - {removed}
        blocked = {underlying[i] for i in demand}

        def available_copies(e):
            return [c for c in range(copies * e, copies * (e + 1)) if c not in blocked]

        tree = next(t for t in tree_list if all(available_copies(e) for e in t))
        chosen = {available_copies(e)[0] for e in tree}
        route = graph.cut(red | {('E', c) for c in chosen})
        assert extra | demand <= route and graph.circuit_count(route) == 1
    return minimum_cut, failures


def pin_closure(graph, matching):
    """All physical perfect matchings vs directed circulation on complementary disks."""
    match = sorted(matching)
    disks = graph.disks(matching)
    assigned = {}
    for i, (a, b) in enumerate(disks):
        for link in a | b:
            for v in graph.ends[link]:
                assigned[v] = i
    arcs = []
    for e in match:
        u, v = graph.ends[e]
        if graph.color[u]:
            u, v = v, u
        arcs.append((assigned[u], assigned[v]))
    assert Counter(arcs) == Counter((v, u) for u, v in arcs)
    assert all(u != v for u, v in arcs)

    # A physical perfect matching uses the subset of M dropped by its 2-factor.
    neighbors = defaultdict(list)
    sites = {v: i for i, v in enumerate(graph.vertices)}
    weights = {e: 1 << i for i, e in enumerate(match)}
    for i, (a, b) in enumerate(graph.ends):
        u, v = sites[a], sites[b]
        neighbors[u].append((v, weights.get(i, 0)))
        neighbors[v].append((u, weights.get(i, 0)))
    universe = (1 << len(match)) - 1
    droppable = [0] * (universe + 1)

    def complete(free, omitted):
        if free == 0:
            droppable[omitted] = omitted
            return
        bit = free & -free
        u = bit.bit_length() - 1
        for v, mark in neighbors[u]:
            other = 1 << v
            if free & other:
                complete(free ^ bit ^ other, omitted | mark)

    complete((1 << len(sites)) - 1, 0)
    for i in range(len(match)):
        bit = 1 << i
        for allowed in range(universe + 1):
            if allowed & bit:
                droppable[allowed] |= droppable[allowed ^ bit]
    smallest = len(match)
    for allowed, actual in enumerate(droppable):
        reach = [{u} for u in range(len(disks))]
        for j, (u, v) in enumerate(arcs):
            if (allowed >> j) & 1:
                reach[u].add(v)
        for k in range(len(disks)):
            for row in reach:
                if k in row:
                    row.update(reach[k])
        predicted = sum(1 << j for j, (u, v) in enumerate(arcs)
                        if (allowed >> j) & 1 and u in reach[v])
        assert predicted == actual
        if actual == 0:
            smallest = min(smallest, len(match) - allowed.bit_count())
    assert 2 * smallest == len(match)
    return universe + 1, smallest


def physical_complements(g, prescribed):
    """Enumerate 2-factors with prescribed edges by matching in the actual graph."""
    sites = {v: i for i, v in enumerate(g.vertices)}
    neighbors = [[] for _ in sites]
    for e, (u, v) in enumerate(g.ends):
        if e in prescribed:
            continue
        a, b = sites[u], sites[v]
        neighbors[a].append((b, e))
        neighbors[b].append((a, e))
    masks = [sum(1 << j for j, _ in nbrs) for nbrs in neighbors]
    all_edges = frozenset(range(len(g.ends)))

    def recurse(free, chosen):
        if free == 0:
            yield all_edges - frozenset(chosen)
            return
        remaining = free
        best, degree = None, 4
        while remaining:
            bit = remaining & -remaining
            remaining -= bit
            i = bit.bit_length() - 1
            available = (free & masks[i]).bit_count()
            if available < degree:
                best, degree = i, available
                if degree == 0:
                    return
        for j, e in neighbors[best]:
            bit = 1 << j
            if bit & free:
                chosen.append(e)
                yield from recurse(free ^ (1 << best) ^ bit, chosen)
                chosen.pop()

    yield from recurse((1 << len(sites)) - 1, [])


def reduced_pins(q, copies, k, g, matching):
    start = len(q.faces)
    optional_arcs = {}
    for i in matching:
        a, b = g.ends[i]
        if g.color[a]:
            a, b = b, a
        assert a[:2] == b[:2]
        optional_arcs[a[0], a[1]] = (a[2], b[2], i)
    optional = set()
    chosen_end = []
    for e, (u, v) in enumerate(q.endpoints):
        face_a, face_b = sorted(side[0] for side in q.sides[e])
        path = [face_a, *(start + e * (copies - 1) + j for j in range(copies - 1)), face_b]
        assert k.sides[copies * e][0][0] == face_a
        endpoint = u if optional_arcs[u, copies * e][0] == face_a else v
        chosen_end.append(endpoint)
        for j, (a, b) in enumerate(zip(path, path[1:])):
            tail, head, link = optional_arcs[endpoint, e * copies + j]
            assert (tail, head) == (a, b)
            other = v if endpoint == u else u
            assert optional_arcs[other, e * copies + j][:2] == (b, a)
            optional.add(link)
    retained = matching - optional
    extra = set()
    for i, wall in enumerate(g.walls):
        p = dict(wall)
        if 'R' in p and p.get('F', -1) >= start:
            e = (p['F'] - start) // (copies - 1)
            if chosen_end[e] == p['R']:
                extra.add(i)
    return retained, extra


def reduced_matching(q, copies, k, g, matching, tree_list):
    start = len(q.faces)
    retained, extra = reduced_pins(q, copies, k, g, matching)
    prescribed = retained | extra
    touched = Counter(v for i in prescribed for v in g.ends[i])
    assert set(touched.values()) == {1} and len(prescribed) == (2 * copies - 1) * len(q.endpoints)
    free = set(g.vertices) - set(touched)
    assert len(free) == 2 * len(q.endpoints)
    # A source disk's free black sites have no free neighbor.
    holes = {v for v in free if v[2] == 0}
    assert holes and all(g.color[v] == 0 for v in holes)
    assert not any(x in free and y in free and (x in holes or y in holes) for x, y in g.ends)
    assert all(v[2] < start for v in free)

    hist, expected, _ = enumerate_covers(g, matching, extra)
    independently = Counter()
    physical = set()
    for route in physical_complements(g, prescribed):
        assert matching <= route
        loops = g.circuit_count(route)
        independently[loops] += 1
        if loops == 1:
            physical.add(route)
    assert independently == hist and physical == expected

    tested = 0
    if len(q.vertices) == 4:
        # Direct physical enumeration even with ALL extra RF pins freed: retained
        # RE alone still imposes the entire perfect matching.
        total = 0
        for route in physical_complements(g, retained):
            assert matching <= route
            total += 1
        assert total == 2 ** len(k.faces)
        # For all retained-RE submasks, directly compare available copy-tree
        # tour multiplicity to its product formula. All extras are free to pin.
        indexed = sorted(retained)
        selected_copies = {link: dict(g.walls[link])['E'] for link in indexed}
        canonical = []
        red = {('R', v) for v in q.vertices}
        for tree in tree_list:
            for picked in product(range(copies), repeat=len(tree)):
                copyset = {e * copies + j for e, j in zip(tree, picked)}
                route = g.cut(red | {('E', c) for c in copyset})
                assert g.circuit_count(route) == 1 and extra <= route
                canonical.append(route)
        coverage = [sum(1 << j for j, route in enumerate(canonical) if link in route)
                    for link in indexed]
        intersections = [(1 << len(canonical)) - 1]
        for mask in range(1 << len(indexed)):
            if mask:
                bit = mask & -mask
                intersections.append(intersections[mask ^ bit] & coverage[bit.bit_length() - 1])
            blocked = Counter(selected_copies[link] // copies for j, link in enumerate(indexed)
                              if (mask >> j) & 1)
            hits = sum(prod(copies - blocked[e] for e in tree) for tree in tree_list)
            assert hits == intersections[mask].bit_count()
            if mask.bit_count() < 2 * copies:
                assert hits
            tested += 1
    mixed = mixed_tours(q, copies, g, retained, extra, tree_list)
    return len(prescribed), sum(independently.values()), len(physical), tested, mixed


def mixed_tours(q, copies, g, retained, extra, tree_list):
    """Choose one red edge center or one red digon face per ordinary tree edge."""
    start = len(q.faces)
    groups = [[] for _ in q.endpoints]
    for i in sorted(retained | extra):
        wall = dict(g.walls[i])
        if i in retained:
            base = wall['E'] // copies
            mediator = ('E', wall['E'])
        else:
            base = (wall['F'] - start) // (copies - 1)
            mediator = ('F', wall['F'])
        groups[base].append((i, mediator))
    available = 2 * copies - 1
    assert all(len(group) == available for group in groups)
    r = {('R', u) for u in q.vertices}
    prescribed = retained | extra
    routes = []
    for i, tree in enumerate(tree_list):
        options = (product(range(available), repeat=len(tree)) if len(q.vertices) == 4
                   else [tuple((i + j) % available for j in range(len(tree)))])
        for selection in options:
            picks = [groups[e][j] for e, j in zip(tree, selection)]
            route = g.cut(r | {mediator for _, mediator in picks})
            assert g.circuit_count(route) == 1
            assert prescribed - route == {pin for pin, _ in picks}
            routes.append(frozenset(prescribed - route))
    assert len(set(routes)) == len(routes)
    total = len(tree_list) * available ** (len(q.vertices) - 1)
    signatures = min_hits = covered = 0
    extrema = extremal_counts(q, available, tree_list)
    if len(q.vertices) == 4:
        from math import comb
        assert len(routes) == total
        by_corridor = []
        for group in groups:
            allowed = (1 << total) - 1
            prefixes = [allowed]
            for pin, _ in group:
                allowed &= sum(1 << j for j, missing in enumerate(routes) if pin not in missing)
                prefixes.append(allowed)
            by_corridor.append(prefixes)
        min_hits = total
        by_budget = {}
        for counts in product(range(available + 1), repeat=len(groups)):
            signatures += 1
            covered += prod(comb(available, h) for h in counts)
            counted = (1 << total) - 1
            for prefix, count in zip(by_corridor, counts):
                counted &= prefix[count]
            probability_numerator = sum(prod(available - counts[e] for e in tree)
                                        for tree in tree_list)
            assert counted.bit_count() == probability_numerator
            budget = sum(counts)
            by_budget[budget] = min(by_budget.get(budget, total), probability_numerator)
            if sum(counts) < 2 * available:
                min_hits = min(min_hits, probability_numerator)
            if probability_numerator == 0:
                assert sum(counts) >= 2 * available
        assert covered == 1 << len(prescribed)
        assert min_hits == available ** (len(q.vertices) - 2)
        for k, value in by_budget.items():
            closed = (1 - Fraction(3 * k, 4 * available) if k <= available
                      else max(Fraction(0), Fraction(2 * available - k, 4 * available)))
            assert value == total * closed
            if k < 2 * available:
                assert value == extrema[k]
    # Choose a minimum base cut, realize the physical witness after removing any
    # one pin, and separately check all copies/IDs in this witness family.
    vertex = min(q.vertices, key=lambda v: sum(v in edge for edge in q.endpoints))
    cut = {i for i, endpoints in enumerate(q.endpoints) if vertex in endpoints}
    assert len(cut) == (2 if len(q.vertices) == 4 else 3)
    blocked = {i for e in cut for i, _ in groups[e]}
    assert len(blocked) == available * len(cut)
    assert all(any(e in cut for e in tree) for tree in tree_list)
    for free_pin in blocked:
        alternatives = [[(i, med) for i, med in group if i not in blocked or i == free_pin]
                        for group in groups]
        tree = next(tree for tree in tree_list if all(alternatives[e] for e in tree))
        route = g.cut(r | {alternatives[e][0][1] for e in tree})
        assert blocked - {free_pin} <= route and g.circuit_count(route) == 1
    return (total, len(routes), signatures, covered, min_hits,
            {k: Fraction(v, total) for k, v in extrema.items() if k % available in (0, available - 1)})


def extremal_counts(q, b, tree_list):
    edge_count = len(q.endpoints)
    connectivity = 2 if len(q.vertices) == 4 else 3
    n = len(q.vertices)
    total = len(tree_list) * b ** (n - 1)
    by_budget = {}
    all_edges = tuple(range(edge_count))
    for k in range(connectivity * b):
        s, r = divmod(k, b)
        smallest = total
        for full in combinations(all_edges, s):
            surviving = [tree for tree in tree_list if all(e not in tree for e in full)]
            limit = max(sum(e in tree for tree in surviving) for e in all_edges if e not in full)
            hits = b ** (n - 2) * (b * len(surviving) - r * limit)
            smallest = min(smallest, hits)
        by_budget[k] = smallest
        assert smallest * n ** s * b >= total * (b - r)
    if n == 8:
        # All physical pin histograms up to budget four on the 12-corridor cube.
        # Include/exclude marked edge colors via exact tree containment counts.
        containing = Counter(piece for tree in tree_list for j in range(5)
                             for piece in combinations(tree, j))
        for k in range(5):
            smallest = total
            for multiset in combinations_with_replacement(all_edges, k):
                counts = Counter(multiset)
                numerator = sum((-1) ** j * b ** (n - 1 - j) * containing[piece]
                                * prod(counts[e] for e in piece)
                                for j in range(len(counts) + 1)
                                for piece in combinations(counts, j))
                smallest = min(smallest, numerator)
            assert smallest == by_budget[k]
    return by_budget


def delete_marked_edge(old, marked):
    """Merge the plane disks on either side of a non-bridge marked edge."""
    paths, faces = [], []
    for walk in old.faces:
        location = next((i for i, (_, e) in enumerate(walk) if e == marked), None)
        vertices = [u for u, _ in walk]
        if location is None:
            faces.append(vertices)
        else:
            paths.append(vertices[location + 1:] + vertices[:location + 1])
    first, second = paths
    assert first[-1] == second[0] and second[-1] == first[0]
    faces.append(first[:-1] + second[:-1])
    return PlaneMap.simple(faces)


def radial_control(old):
    j = delete_marked_edge(old, 0)
    n = len(j.vertices)
    squares = []
    for e in range(len(j.endpoints)):
        (f, u, v), (h, _, _) = j.sides[e]
        squares.append((u, n + f, v, n + h))
    q = PlaneMap.simple(squares)
    anchors = q.vertices
    assert len(anchors) == 3 * n // 2 + 1
    copies = 2
    thick = q.corridor(copies)
    g = flags(thick)
    matching = {i for i, wall in enumerate(g.walls) if {p[0] for p in wall} == {'R', 'E'}}
    retained, extra = reduced_pins(q, copies, thick, g, matching)
    pins = retained | extra
    feasible = []
    perfect = {}
    histogram = Counter()
    for mask in range(1 << len(j.endpoints)):
        selected = [e for e in range(len(j.endpoints)) if (mask >> e) & 1]
        used = [u for e in selected for u in j.endpoints[e]]
        is_matching = len(set(used)) == len(used)
        count = len(components(j.vertices, [pair for e, pair in enumerate(j.endpoints)
                                            if not ((mask >> e) & 1)]))
        if is_matching and len(used) == n:
            perfect[mask] = count

        links = [(v, len(anchors) + e) for e in selected for v in squares[e]]
        sites = anchors + [len(anchors) + e for e in selected]
        pieces = len(components(sites, links))
        assert (len(links) == len(sites) - pieces) == (is_matching and count == 1)
        if not (is_matching and count == 1):
            continue
        feasible.append(mask)
        # The original quadrilateral stars form a forest. Bridge its components
        # using Q edges, realized by private digon F centers only (all M is kept).
        red = {('R', v) for v in anchors} | {('F', e) for e in selected}
        for e, endpoints in enumerate(q.endpoints):
            new_count = len(components(sites, links + [endpoints]))
            if new_count < pieces:
                pieces = new_count
                links.append(endpoints)
                red.add(('F', len(q.faces) + e * (copies - 1)))
        assert pieces == 1
        route = g.cut(red)
        missing = len(pins - route)
        assert matching <= route and g.circuit_count(route) == 1
        assert missing == len(anchors) - 1 - 3 * len(selected) == 3 * (n // 2 - len(selected))
        histogram[missing] += 1
    assert perfect
    for mask, initial_count in perfect.items():
        best = max(s.bit_count() for s in feasible if (s & mask) == s)
        assert 3 * (n // 2 - best) == 3 * (initial_count - 1)
    return 1 << len(j.endpoints), dict(sorted(histogram.items())), dict(Counter(perfect.values()))


if __name__ == '__main__':
    main()
