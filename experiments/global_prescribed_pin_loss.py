"""Exact physical controls for arbitrary old colors and compressed corridor optimization."""
from collections import Counter

from prescribed_planar_hamilton_edges import (
    PlaneMap, delete_marked_edge, flags, physical_complements, reduced_pins
)


class Forest:
    def __init__(self, sites):
        self.parent = {v: v for v in sites}

    def root(self, v):
        while self.parent[v] != v:
            self.parent[v] = self.parent[self.parent[v]]
            v = self.parent[v]
        return v

    def join(self, u, v):
        a, b = self.root(u), self.root(v)
        if a == b:
            return False
        self.parent[a] = b
        return True


def layout(q, copies):
    thick = q.corridor(copies)
    graph = flags(thick)
    matching = {i for i, wall in enumerate(graph.walls) if {p[0] for p in wall} == {'R', 'E'}}
    retained, extra = reduced_pins(q, copies, thick, graph, matching)
    pinned_end = {}
    for i in retained:
        wall = dict(graph.walls[i])
        e = wall['E'] // copies
        assert pinned_end.setdefault(e, wall['R']) == wall['R']
    return graph, retained | extra, pinned_end


def first_colors(q):
    return tuple(('R', v) for v in q.vertices) + tuple(('F', f) for f in range(len(q.faces)))


def height(q):
    values = [1] * len(q.faces)
    for f in range(len(q.faces)):
        for _, e in q.faces[f]:
            for h, _, _ in q.sides[e]:
                if h < f:
                    values[f] = max(values[f], 1 + values[h])
    return max(values)


def compressed(q, copies, pin_vertex, colors):
    """Minimum-loss lift of these old colors, or None. Red is 0."""
    red = {u for u, x in colors.items() if not x}
    if not red:
        return None
    forest = Forest(red)
    for f, face in enumerate(q.faces):
        for v, _ in face:
            if ('F', f) in red and ('R', v) in red and not forest.join(('R', v), ('F', f)):
                return None
    options = []
    active = set()
    backward = split = 0
    full_faces = []
    mixed = []
    for f, face in enumerate(q.faces):
        count = sum(colors['R', v] == colors['F', f] for v, _ in face)
        if count == len(face):
            full_faces.append(f)
        elif count:
            mixed.append(count)
    for e, (u, v) in enumerate(q.endpoints):
        (f, _, _), (g, _, _) = q.sides[e]
        x, y = colors['R', u], colors['R', v]
        a, b = colors['F', f], colors['F', g]
        if x != y:
            if a != b:
                return None
            split += 1
            backward += (colors['R', pin_vertex[e]] != a)
        elif a == b:
            if x == a:
                return None
            # Baseline chooses blue endpoints. Connecting red costs +/-1.
            if x == 0:
                options.append((1, e, ('R', u), ('R', v)))
            else:
                active.add(e)
                options.append((-1, e, ('F', f), ('F', g)))
    for price, e, u, v in sorted(options):
        if forest.join(u, v):
            if price > 0:
                active.add(e)
            else:
                active.remove(e)
    if len({forest.root(v) for v in red}) != 1:
        return None
    red = set(red)
    for e, (u, v) in enumerate(q.endpoints):
        x, y = colors['R', u], colors['R', v]
        f = q.sides[e][0][0]
        for j in range(copies):
            c = (1 - colors['F', f]) if x != y else (1 - x)
            if not c:
                red.add(('E', e * copies + j))
        for j in range(copies - 1):
            c = colors['F', f] if x != y else 1 - x
            if x == y and e in active and j == 0:
                c = x
            if not c:
                red.add(('F', len(q.faces) + e * (copies - 1) + j))
    loss = (2 * copies - 1) * backward + len(active)
    repair = len(q.vertices) - 1 - 3 * len(full_faces)
    assert split <= height(q) * backward
    assert repair <= len(active) + sum(mixed) <= len(active) + 3 * split
    return loss, repair, red, split, backward, active, full_faces


def face_colors_from_tour(graph, route):
    adjacent = {}
    for i, (v, w) in enumerate(graph.walls):
        parity = int(i in route)
        adjacent.setdefault(v, []).append((w, parity))
        adjacent.setdefault(w, []).append((v, parity))
    colors = {('R', 0): 0}
    todo = list(colors)
    while todo:
        v = todo.pop()
        for w, p in adjacent[v]:
            c = colors[v] ^ p
            if w not in colors:
                colors[w] = c
                todo.append(w)
            assert colors[w] == c
    assert len(colors) == len(adjacent)
    return colors


def old_matching_check(j, chosen):
    ends = [u for i in chosen for u in j.endpoints[i]]
    assert len(ends) == len(set(ends))
    remaining = Forest(j.vertices)
    for i, (u, v) in enumerate(j.endpoints):
        if i not in chosen:
            remaining.join(u, v)
    assert len({remaining.root(v) for v in j.vertices}) == 1


def three_level_radial(old):
    """Exact tiny four coloring followed by Tait differences, as in the construction."""
    face_colors = {}
    for f, face in enumerate(old.faces):
        used = {face_colors[h] for _, e in face for h, _, _ in old.sides[e] if h in face_colors}
        face_colors[f] = next(c for c in range(4) if c not in used)
    by_ends = {ends: face_colors[old.sides[e][0][0]] ^ face_colors[old.sides[e][1][0]]
               for e, ends in enumerate(old.endpoints)}
    j = delete_marked_edge(old, 0)
    order = sorted(range(len(j.endpoints)), key=lambda e: by_ends[j.endpoints[e]])
    faces = []
    for e in order:
        (f, u, v), (g, _, _) = j.sides[e]
        faces.append((u, len(j.vertices) + f, v, len(j.vertices) + g))
    q = PlaneMap.simple(faces)
    assert height(q) <= 3
    return q, (j, order)


def macro_assignments(q):
    # Split corridors equate their two exterior face colors before enumeration.
    for mask in range(1 << (len(q.vertices) - 1)):
        x = {('R', u): 0 if i == 0 else (mask >> (i - 1)) & 1 for i, u in enumerate(q.vertices)}
        ties = Forest(range(len(q.faces)))
        for e, (u, v) in enumerate(q.endpoints):
            if x['R', u] != x['R', v]:
                (f, _, _), (g, _, _) = q.sides[e]
                ties.join(f, g)
        classes = sorted({ties.root(f) for f in range(len(q.faces))})
        indices = [classes.index(ties.root(f)) for f in range(len(q.faces))]
        for word in range(1 << len(classes)):
            yield x | {('F', f): (word >> i) & 1 for f, i in enumerate(indices)}


def profile(q, copies, *, direct=False, j=None):
    graph, pins, pinned_end = layout(q, copies)
    coords = first_colors(q)
    minima = {}
    order_height = height(q)
    uniform = diverse = 10**9
    mixed_routes = Counter()
    for colors in macro_assignments(q):
        optimization = compressed(q, copies, pinned_end, colors)
        if optimization is None:
            continue
        loss, repair, red, split, backward, active, chosen = optimization
        route = graph.cut(red)
        assert graph.circuit_count(route) == 1 and len(pins - route) == loss
        minima[tuple(colors[p] for p in coords)] = loss
        if split:
            diverse = min(diverse, loss)
            assert loss >= 2 * copies - 1
            mixed_routes[backward] += 1
        else:
            uniform = min(uniform, loss)
            assert loss == repair
        if 2 * copies - 1 >= 3 * order_height:
            assert repair <= loss
        if j is not None:
            source, order = j
            old_matching_check(source, [order[f] for f in chosen])
    if 2 * copies - 1 >= 3 * order_height:
        assert uniform == min(minima.values())
    checked = 0
    if direct:
        independent = {}
        for route in physical_complements(graph, set()):
            if graph.circuit_count(route) != 1:
                continue
            checked += 1
            all_colors = face_colors_from_tour(graph, route)
            key = tuple(all_colors[v] for v in coords)
            loss = len(pins - route)
            independent[key] = min(loss, independent.get(key, loss))
            optimization = compressed(q, copies, pinned_end, {p: all_colors[p] for p in coords})
            assert optimization is not None
            _, repair, _, split, backward, _, _ = optimization
            cost_in_uniform = loss - (2 * copies - 1) * backward
            assert 0 <= cost_in_uniform and repair <= cost_in_uniform + 3 * split
        assert independent == minima
    return len(minima), checked, min(minima.values()), uniform, diverse, dict(mixed_routes)


def main():
    square = PlaneMap.simple([(0, 1, 2, 3), (0, 3, 2, 1)])
    cube = PlaneMap.simple([(0, 3, 2, 1), (4, 5, 6, 7), (0, 1, 5, 4),
                            (1, 2, 6, 5), (2, 3, 7, 6), (3, 0, 4, 7)])
    tetra = PlaneMap.simple([(0, 1, 2), (0, 3, 1), (0, 2, 3), (1, 3, 2)])
    r4, j4 = three_level_radial(tetra)
    r8, j8 = three_level_radial(cube)
    print('Counts (feasible old colorings, all physical tours enumerated, optimum, uniform',
          'optimum, nonuniform optimum, nonuniform colorings by backward corridors)')
    for q, copies, label, check, old in ((square, 2, 'C4', True, None),
                                         (square, 3, 'C4', True, None),
                                         (cube, 2, 'cube', False, None),
                                         (r4, 2, 'radial K4−uv', False, j4),
                                         (r4, 5, 'radial K4−uv', False, j4),
                                         (r8, 5, 'radial cube−uv', False, j8)):
        print(label, copies, profile(q, copies, direct=check, j=old))


if __name__ == '__main__':
    main()
