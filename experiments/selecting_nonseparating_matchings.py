"""Certificates on the old cubic marked graphs, using only Python's standard library."""
from collections import Counter
from itertools import combinations


BASE = [(0, 2), (0, 3), (0, 6), (1, 5), (1, 10), (1, 12), (2, 8), (2, 13),
        (3, 7), (3, 9), (4, 5), (4, 6), (4, 10), (5, 11), (6, 9), (7, 9),
        (7, 11), (8, 10), (8, 12), (11, 13), (12, 13)]
POLE = [(0, 1), (0, 3), (0, 7), (1, 4), (1, 9), (2, 6), (2, 8), (2, 9),
        (3, 8), (3, 9), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8)]
# Tutte's graph, NetworkX vertex numbering. Each edge is listed from its smaller endpoint.
TUTTE_UP = [
    (1, 2, 3), (4, 26), (10, 11), (18, 19), (5, 33), (6, 29), (7, 27), (8, 14),
    (9, 38), (10, 37), (39,), (12, 39), (13, 35), (14, 15), (34,), (16, 22),
    (17, 44), (18, 43), (45,), (20, 45), (21, 41), (22, 23), (40,), (24, 27),
    (25, 32), (26, 31), (33,), (28,), (29, 32), (30,), (31, 33), (32,), (), (),
    (35, 38), (36,), (37, 39), (38,), (), (), (41, 44), (42,), (43, 45), (44,), (), ()]
TUTTE = [(v, w) for v, larger in enumerate(TUTTE_UP) for w in larger]


def edge(a, b):
    return tuple(sorted((a, b)))


def neighbors(edges, vertices):
    adj = {v: set() for v in vertices}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def components(edges, vertices):
    adj = neighbors(edges, vertices)
    todo = set(adj)
    count = 0
    while todo:
        count += 1
        stack = [todo.pop()]
        while stack:
            new = adj[stack.pop()] & todo
            todo -= new
            stack.extend(new)
    return count


def vertex_set(edges):
    return {v for e in edges for v in e}


def pack(mask, edges):
    return frozenset(e for i, e in enumerate(edges) if mask >> i & 1)


def matchings(adj, open_sites):
    if not open_sites:
        yield frozenset()
        return
    v = min(open_sites, key=lambda a: (len(adj[a] & open_sites), a))
    for w in adj[v] & open_sites:
        for inner in matchings(adj, open_sites - {v, w}):
            yield inner | {edge(v, w)}


def surface_check(edges):
    sites = vertex_set(edges)
    adj = neighbors(edges, sites)
    for a, b in combinations(sites, 2):
        keep = sites - {a, b}
        assert components([e for e in edges if keep.issuperset(e)], keep) == 1
    # Generate peripheral chordless cycles as candidate faces, then verify a sphere.
    faces = set()
    def extend(path):
        for nxt in adj[path[-1]]:
            if nxt == path[0] and len(path) >= 3:
                cycle = tuple(path if path[1] < path[-1] else [path[0]] + path[:0:-1])
                left = sites.difference(cycle)
                if components([e for e in edges if left.issuperset(e)], left) == 1:
                    if all(len(adj[v].intersection(cycle)) == 2 for v in cycle):
                        faces.add(cycle)
            elif nxt > path[0] and nxt not in path:
                extend(path + [nxt])
    for start in sites:
        extend([start])
    sides, corners = Counter(), Counter()
    for face in faces:
        for i, v in enumerate(face):
            sides[edge(v, face[i - 1])] += 1
            corners[v, edge(face[i - 1], face[(i + 1) % len(face)])] += 1
    assert sides == Counter({e: 2 for e in edges})
    assert all(corners[v, edge(a, b)] == 1 for v in sites for a, b in combinations(adj[v], 2))
    assert len(sites) - len(edges) + len(faces) == 2


def flip_components(m, t):
    diff = m ^ t
    return components(diff, vertex_set(diff)), len(vertex_set(diff))


def lift(old, center, reference, target, override=None):
    """Replace center by the nine-site pole and lift one prescribed local matching."""
    sites = vertex_set(old)
    incident = sorted(e for e in old if center in e)
    omitted = next(e for e in incident if e in reference)
    incident.remove(omitted)
    ports = dict(zip([omitted] + incident, (1, 3, 7)))
    local = {1: center, **{j: max(sites) + j - 1 for j in range(2, 10)}}
    ref_local = pack(18977, POLE)
    menu = {1: ref_local, 3: pack(6226, POLE), 7: pack(4684, POLE)}
    def glue(old_selection, inner):
        result = {e for e in old_selection if center not in e}
        for e, port in ports.items():
            if e in old_selection:
                a, b = e
                result.add(edge(a + b - center, local[port]))
        result.update(edge(local[a], local[b]) for a, b in inner if 0 not in (a, b))
        return frozenset(result)
    actual_port = next(p for e, p in ports.items() if e in target)
    chosen_local = menu[actual_port] if override is None else pack(override, POLE)
    assert edge(0, actual_port) in chosen_local
    return glue(old, POLE), glue(reference, ref_local), glue(target, chosen_local)


def strict_trap():
    for es in (BASE, POLE):
        surface_check(es)
    p = frozenset(POLE)
    pv = vertex_set(p)
    h = pack(18977, POLE)
    pgood = [m for m in matchings(neighbors(p, pv), pv) if components(p - m, pv) == 1]
    assert len(pgood) == 5 and h in pgood
    assert {next(v for a, v in m if a == 0): m for m in pgood if (0, 1) not in m} == {
        3: pack(6226, POLE), 7: pack(4684, POLE)}
    assert all(flip_components(h, m) == (2, 8) for m in pgood if (0, 1) not in m)
    mark = (0, 6)
    old = frozenset(BASE)
    ref = pack(214178, BASE)
    sites = vertex_set(old)
    pool = list(matchings(neighbors(old - {mark}, sites), sites))
    opts = [m for m in pool if components(old - m - {mark}, sites) == 1]
    assert set(opts) == {pack(804113, BASE), pack(305298, BASE)}
    assert all(flip_components(ref, t) == (2, 10) for t in opts)
    opts = [pack(804113, BASE), pack(305298, BASE)]
    plateau = [ref, pack(673057, BASE)]
    for level in range(8):
        sites = vertex_set(old)
        assert mark not in ref and components(old - ref - {mark}, sites) == 2
        for target in opts:
            assert components(old - target - {mark}, sites) == 1
            assert flip_components(ref, target) == (level + 2, 10 + 6 * level)
        assert len(plateau) == level + 2 and plateau[0] == ref
        assert all(components(old - m - {mark}, sites) == 2 for m in plateau)
        assert all(flip_components(a, b)[0] == 1
                   for a, b in zip(plateau, plateau[1:] + [opts[0]]))
        root_mate = next(e for e in ref if 1 in e)
        assert all(root_mate in m for m in plateau)
        alternatives = sorted(e for e in old if 1 in e and e != root_mate)
        prep = 6529 if alternatives[0] in opts[0] else 9793
        new_plateau = [lift(old, 1, ref, m)[2] for m in plateau]
        new_plateau.append(lift(old, 1, ref, plateau[-1], override=prep)[2])
        plateau = new_plateau
        lifted = [lift(old, 1, ref, target) for target in opts]
        old, ref, _ = lifted[0]
        opts = [row[2] for row in lifted]
    return len(pool), len(pgood)


def tait_classes(edges):
    edges, sites = frozenset(edges), vertex_set(edges)
    adj = neighbors(edges, sites)
    for m in matchings(adj, sites):
        rest = edges - m
        red, blue = set(), set()
        cycle_adj = neighbors(rest, sites)
        todo = set(sites)
        while todo:
            start = min(todo)
            prev, v = None, start
            cycle = []
            while v in todo:
                todo.remove(v)
                w = min(cycle_adj[v] - {prev})
                cycle.append(edge(v, w))
                prev, v = v, w
            if len(cycle) % 2:
                break
            red.update(cycle[::2])
            blue.update(cycle[1::2])
        else:
            return m, frozenset(red), frozenset(blue)
    raise AssertionError("no Tait coloring")


def common_basis(ground, first, second):
    selected = set()
    while True:
        outside = set(ground) - selected
        queue = [e for e in outside if first(selected | {e})]
        prev = dict.fromkeys(queue)
        for e in queue:
            if e in outside:
                if second(selected | {e}):
                    while e is not None:
                        selected.symmetric_difference_update({e})
                        e = prev[e]
                    break
                steps = [f for f in selected if second((selected - {f}) | {e})]
            else:
                steps = [f for f in outside if first((selected - {e}) | {f})]
            for f in steps:
                if f not in prev:
                    prev[f] = e
                    queue.append(f)
        else:
            return selected


def check_half_point(edges):
    all_edges, sites = frozenset(edges), vertex_set(edges)
    colors = tait_classes(edges)
    mark = min(colors[0])
    j = all_edges - {mark}
    supported = colors[1] | colors[2]
    r = len(sites) // 2
    def corank(s):
        return len(s) + 1 - components(j - s, sites)
    basis = common_basis(supported, lambda s: corank(s) == len(s),
                        lambda s: corank(supported - s) == r)
    assert len(basis) == len(supported - basis) == r
    assert components(j - basis, sites) == components(j - (supported - basis), sites) == 1
    assert all(vertex_set(m) == sites and len(m) == r for m in colors)
    return len(sites), mark


def pole_paths():
    # Hamiltonian paths in the punctured Tutte graph, stopping at the second terminal.
    vertices = set(range(1, 46))
    edges = [e for e in TUTTE if 0 not in e]
    adj = neighbors(edges, vertices)
    bits = {v: sum(1 << w for w in ws) for v, ws in adj.items()}
    all_sites = sum(1 << v for v in vertices)
    counts = []
    for first, last in combinations((1, 2, 3), 2):
        def visit(v, rest):
            if v == last:
                return int(not rest)
            choices = bits[v] & rest
            # A neighbor losing its second available edge must be the immediate successor.
            for w in adj[v]:
                bit = 1 << w
                if rest & bit and w != last and (bits[w] & rest).bit_count() < 2:
                    choices &= bit
            count = 0
            while choices:
                bit = choices & -choices
                choices ^= bit
                count += visit(bit.bit_length() - 1, rest ^ bit)
            return count
        counts.append(visit(first, all_sites ^ (1 << first)))
    assert counts == [0, 0, 0]
    return counts


def complete_image_pole_control():
    old = frozenset(BASE)
    mark = (0, 6)
    reference = pack(1115732, BASE)
    targets = [pack(t, BASE) for t in (804113, 305298)]
    counts = []
    squares = []
    for k in range(7):
        sites = vertex_set(old)
        s = reference - {mark}
        assert mark in reference and len(s) * 2 == len(sites) - 2
        assert components(old - {mark} - s, sites) == 1
        currents = []
        for target in targets:
            assert mark not in target and components(old - {mark} - target, sites) == 1
            diff = s ^ target
            av = vertex_set(diff)
            adj = neighbors(diff, av)
            assert {x for x in av if len(adj[x]) == 1} == set(mark)
            assert all(1 <= len(a) <= 2 for a in adj.values())
            circuits = components(diff, av) - 1
            assert all(square.issubset(diff) for square in squares)
            currents.append(circuits)
        assert currents == [k, k + 1]
        counts.append(currents)
        if k == 1:
            allowed = list(matchings(neighbors(old - {mark}, sites), sites))
            assert {m for m in allowed if components(old - {mark} - m, sites) == 1} == set(targets)
        offset = max(sites) - 1
        squares.append({edge(offset + a, offset + b)
                        for a, b in ((2, 6), (6, 5), (5, 8), (8, 2))})
        lifted = [lift(old, 0, reference, t) for t in targets]
        old, reference, _ = lifted[0]
        targets = [x[2] for x in lifted]
    return counts[-1]


def double_star(amount):
    # A and B cross. Each U crosses only A and each V only B; delete U0 for the mark.
    us, vs = [('u', i) for i in range(amount + 1)], [('v', i) for i in range(amount)]
    names = ['A'] + us + vs + ['B'] + vs[::-1] + ['A', 'B'] + us[::-1]
    chords = {name: tuple(i for i, label in enumerate(names) if name == label)
              for name in set(names)}
    n = len(names)
    rim = {edge(i, (i + 1) % n) for i in range(n)}
    mark = chords.pop(('u', 0))
    values = set(chords.values())
    def crosses(first, second):
        a, b = first
        c, d = second
        return (a < c < b) != (a < d < b)
    crossing = {frozenset((p, q)) for p, q in combinations(values, 2) if crosses(p, q)}
    cover = {chords['A'], chords['B']}
    assert all(e & cover for e in crossing)
    assert any(a.isdisjoint(b) for a, b in combinations(crossing, 2))  # two disjoint edges
    assert len(crossing) == 2 * amount + 1

    def triangulate(poly, diagonals):
        if not diagonals:
            return [{poly[0], poly[i], poly[i + 1]} for i in range(1, len(poly) - 1)]
        cut = min(diagonals)
        i, j = sorted(poly.index(x) for x in cut)
        left, right = poly[i:j + 1], poly[j:] + poly[:i + 1]
        return (triangulate(left, {e for e in diagonals - {cut} if set(e) <= set(left)})
                + triangulate(right, {e for e in diagonals - {cut} if set(e) <= set(right)}))
    bags = triangulate(list(range(n)), values - cover)
    tree = [(i, j) for i, j in combinations(range(len(bags)), 2) if len(bags[i] & bags[j]) == 2]
    assert len(tree) == len(bags) - 1 and components(tree, range(len(bags))) == 1
    chosen_endpoints = {a for a, b in cover}
    bags = [b | chosen_endpoints for b in bags]
    assert max(map(len, bags)) <= 5
    for v in range(n):
        touched = {j for j, b in enumerate(bags) if v in b}
        assert components([e for e in tree if set(e) <= touched], touched) == 1
    j_edges = rim | values
    assert all(any(set(e) <= b for b in bags) for e in j_edges)
    sites = set(range(n))
    full = j_edges | {mark}
    for a, b in combinations(sites, 2):
        keep = sites - {a, b}
        assert components([e for e in full if keep.issuperset(e)], keep) == 1
    start, finish = mark
    adj = neighbors(j_edges, sites)
    def walk(v, left):
        if v == finish:
            return int(not left)
        return sum(walk(w, left - {w}) for w in adj[v] & left)
    num = walk(start, sites - {start})
    assert num == sum(components(j_edges - m, sites) == 1 for m in matchings(adj, sites))
    return n, num


if __name__ == '__main__':
    added = complete_image_pole_control()
    print(f"One-defect chain with six poles: one augmenting path and {added} cycles for the two targets.")
    print(f"Crossing-cover two, width at most four: {double_star(3)} (sites, terminal paths).")
    pool_size, local_hamilton = strict_trap()
    print(f"Marked 14-site polyhedron: {pool_size} matchings, two improvements. "
          f"Ten-site pole: {local_hamilton} Hamilton cycles. Eight levels of strict traps and neutral bypasses verified.")
    for graph in (BASE, POLE, TUTTE):
        n, mark = check_half_point(graph)
        print(f"Two matchings and two cographic bases have identical total on {n} sites, mark {mark}.")
    print(f"All Tutte pole terminal path counts: {pole_paths()}")
