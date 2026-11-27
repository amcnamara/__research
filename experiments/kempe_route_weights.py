"""Physical cubic covers, dual Kempe components, and two punctured-polyhedron controls."""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product

from counting_seed_exchanges import Host
from prescribed_planar_hamilton_edges import PlaneMap, components, physical_complements, truncation


# The faces of a sphere triangulation. Its 14 triangles are the cubic primal vertices.
CAP_TRIANGLES = [(1, 0, 2), (1, 2, 7), (4, 0, 2), (0, 3, 4), (2, 3, 4), (0, 3, 6),
                 (0, 6, 8), (3, 5, 6), (3, 2, 7), (1, 5, 7), (3, 5, 7), (0, 1, 8),
                 (5, 6, 8), (1, 5, 8)]


def tri_edges(triangles):
    sides = {}
    for f, tri in enumerate(triangles):
        for a, b in combinations(tri, 2):
            sides.setdefault(tuple(sorted((a, b))), []).append(f)
    assert all(len(link) == 2 for link in sides.values())
    return sides


def check_sphere(triangles):
    sides = tri_edges(triangles)
    vertices = sorted({v for tri in triangles for v in tri})
    assert len(vertices) - len(sides) + len(triangles) == 2
    for v in vertices:
        links = [tuple(x for x in tri if x != v) for tri in triangles if v in tri]
        occurrences = Counter(x for pair in links for x in pair)
        assert set(occurrences.values()) == {2} and len(components(occurrences, links)) == 1
    return list(sides.values())


def hamilton_matchings(ends):
    g = Host(ends)
    edges = frozenset(range(len(ends)))
    return [edges - c for c in physical_complements(g, set()) if g.cycles(c) == 1]


def frozen(hams, m):
    all_edges = frozenset(range(m))
    return next(trip for trip in combinations(hams, 3) if frozenset.union(*trip) == all_edges)


def face_colorings(triangles):
    """Fix the labels of the first triangle, enumerating each coloring modulo S4 once."""
    sites = sorted({v for tri in triangles for v in tri})
    adj = {v: set() for v in sites}
    for a, b in tri_edges(triangles):
        adj[a].add(b)
        adj[b].add(a)
    colors = dict(zip(triangles[0], range(3)))
    output = []
    def visit():
        if len(colors) == len(sites):
            output.append(tuple(colors[v] for v in sites))
            return
        v = max((v for v in sites if v not in colors),
                key=lambda x: (len({colors[n] for n in adj[x] if n in colors}), len(adj[x])))
        for c in set(range(4)) - {colors[n] for n in adj[v] if n in colors}:
            colors[v] = c
            visit()
            del colors[v]
    visit()
    return adj, output


def partition(adj, colors, subset):
    sites = [x for x in adj if colors[x] in subset]
    edges = [(x, y) for x in sites for y in adj[x] if x < y and colors[y] in subset]
    return len(components(sites, edges))


def color_orbit(adj, root, boundary):
    def normalize(word):
        order = [word[i] for i in boundary]
        order += list(set(range(4)) - set(order))
        return tuple(order.index(c) for c in word)
    start = normalize(root)
    seen = {start}
    todo = deque(seen)
    while todo:
        word = todo.pop()
        for a, b in combinations(range(4), 2):
            rest = {i for i in adj if word[i] in (a, b)}
            while rest:
                v = next(iter(rest))
                cc, pending = {v}, [v]
                rest.remove(v)
                while pending:
                    nxt = adj[pending.pop()] & rest
                    rest -= nxt
                    cc.update(nxt)
                    pending.extend(nxt)
                changed = normalize([a ^ b ^ c if i in cc else c for i, c in enumerate(word)])
                if changed not in seen:
                    seen.add(changed)
                    todo.append(changed)
    return seen


def private_recolorings(adj, proper, frozen_color, palette, budget):
    boundary = set(CAP_TRIANGLES[0])
    edges = [(a, b) for a in adj for b in adj[a] if a < b]
    dist = {frozen_color: 0}
    todo = deque(dist)
    while todo:
        word = todo.popleft()
        for v in adj.keys() - boundary:
            for c in set(range(palette)) - {word[v]}:
                change = word[:v] + (c,) + word[v + 1:]
                if change in dist or sum(change[a] == change[b] for a, b in edges) > budget:
                    continue
                dist[change] = dist[word] + 1
                todo.append(change)
    return len(dist), sorted(dist[x] for x in proper)


def cap_properties():
    ends = check_sphere(CAP_TRIANGLES)
    hams = hamilton_matchings(ends)
    ports = [i for i, pair in enumerate(ends) if 0 in pair]
    assert ports == [0, 1, 2]
    assert [sum(e in h for h in hams) for e in ports] == [1, 3, 3]
    adj, colors = face_colorings(CAP_TRIANGLES)
    sides = list(tri_edges(CAP_TRIANGLES))
    tables = Counter()
    by_sector = {False: Counter(), True: Counter()}
    for word in colors:
        assert all(word[a] != word[b] for a, b in sides)
        factors = [frozenset(i for i, (a, b) in enumerate(sides) if word[a] ^ word[b] == z)
                   for z in (1, 2, 3)]
        # Each retained union is the interface of a complementary pair of color pairs.
        for z, factor in zip((1, 2, 3), factors):
            assert (factor in hams) == (partition(adj, word, {0, z}) ==
                                        partition(adj, word, set(range(4)) - {0, z}) == 1)
        locked = all(m in hams for m in factors)
        orbit = color_orbit(adj, word, CAP_TRIANGLES[0])
        if locked:
            assert len(orbit) == 1
            frozen_color = word
        else:
            assert len(orbit) == 2
        for m in factors:
            if m in hams:
                port, = set(ports) & m
                by_sector[locked][port] += 1
        tables[sum(m in hams for m in factors)] += 1
    profiles = [[by_sector[k][p] for p in ports] for k in (True, False)]
    assert profiles == [[1, 1, 1], [0, 2, 2]]
    bypass = [private_recolorings(adj, colors, frozen_color, *mode) for mode in [(5, 0), (4, 1)]]
    assert bypass == [(116, [0, 6, 7]), (73, [0, 5, 6])]
    return len(hams), dict(tables), profiles, bypass, tuple(map(sorted, frozen(hams, len(ends))))


def dodeca_control():
    ends = ([(i, (i + 1) % 10) for i in range(10)] + [(i, i + 10) for i in range(10)] +
            [(i + 10, (i + 2) % 10 + 10) for i in range(10)])
    hams = hamilton_matchings(ends)
    assert len(hams) == 30
    ports, pins = (0, 9, 10), {2, 7, 5}
    factors = [[0, 2, 4, 6, 18, 19, 20, 21, 24, 25], [7, 9, 11, 12, 13, 14, 15, 16, 27, 28],
               [1, 3, 5, 8, 10, 17, 22, 23, 26, 29]]
    assert all(frozenset(m) in hams and len(set(m) & pins) == 1 for m in factors)
    assert len(set().union(*factors)) == len(ends)
    counts = tuple(sum(e in h and h.isdisjoint(pins) for h in hams) for e in ports)
    assert counts == (3, 2, 4)
    return counts


def splice(sides, v, guest, guest_v, other_ports):
    """Keep every exterior edge ID; append only surviving interior guest edges."""
    shift = max(x for pair in sides for x in pair) + 1
    ports = [next(x for x in pair if x != guest_v) for pair in guest if guest_v in pair]
    out = list(sides)
    for p, i in zip(ports, other_ports):
        a, b = out[i]
        assert v in (a, b)
        out[i] = (a if a != v else p + shift, b if b != v else p + shift)
    out.extend((a + shift, b + shift) for a, b in guest if guest_v not in (a, b))
    return out


def opposite_marginals():
    tetra = list(combinations(range(4), 2))
    cap = check_sphere(CAP_TRIANGLES)
    marked = 0
    ans = []
    for rewards in ((0, 0), (1, 2)):
        edges = tetra
        for e in rewards:
            # At every insertion the chosen endpoint lies on the original 0 side.
            other = tetra[e][1]
            site = next(v for v in edges[e] if v != other)
            ports = [e] + [j for j, pair in enumerate(edges) if site in pair and j != e]
            edges = splice(edges, site, cap, 0, ports)
        hams = hamilton_matchings(edges)
        odds = Fraction(sum(marked not in m for m in hams), sum(marked in m for m in hams))
        assert odds == (18 if rewards == (0, 0) else Fraction(2, 3))
        ans.append((len(set(x for pair in edges for x in pair)), len(hams), odds))
    return ans


def filtered_mark():
    tetra = list(combinations(range(4), 2))
    cap = check_sphere(CAP_TRIANGLES)
    edges = splice(tetra, 0, cap, 0, [0, 1, 2])
    # At the other endpoint 1, reward the two links 1-2 and 1-3.
    for e in (3, 4):
        far = tetra[e][1]
        v = next(x for x in edges[e] if x != far)
        ports = [e] + [j for j, pair in enumerate(edges) if j != e and v in pair]
        edges = splice(edges, v, cap, 0, ports)
    hams = hamilton_matchings(edges)
    used, omitted = sum(0 not in m for m in hams), sum(0 in m for m in hams)
    assert (used, omitted) == (18, 9)
    return len(Host(edges).vertices), used, omitted


def octagons():
    square = PlaneMap.simple([(0, 1, 2, 3), (0, 3, 2, 1)])
    cube = PlaneMap.simple([(0, 3, 2, 1), (4, 5, 6, 7), (0, 1, 5, 4),
                            (1, 2, 6, 5), (2, 3, 7, 6), (3, 0, 4, 7)])
    result = []
    for q in (square, cube):
        g = truncation(q.corridor(2))
        n = len(q.faces)
        total = success = 0
        cuts = set()
        for x in product((0, 1), repeat=n):
            def label(s):
                t, i = s
                return 0 if t == 'R' else 1 if i >= n else 2 + x[i]
            assert all(label(a) != label(b) for a, b in g.walls)
            red = {s for wall in g.walls for s in wall if label(s) in (0, 2)}
            cut = g.cut(red)
            cuts.add(cut)
            c = g.circuit_count(cut)
            total += 2 ** c
            if c == 1:
                assert 3 * x.count(0) == n + 1
                success += 2
        assert len(cuts) == 2 ** n
        result.append((n, len(cuts), success, total))
    return result


if __name__ == '__main__':
    print('14-site cycles, color types, frozen/nonfrozen profiles and matching classes',
          cap_properties())
    print('dodecahedron outside-orbit traversals obeying 3 pins by omitted port', dodeca_control())
    print('equal-size physical K4 extensions (sites, cycles, marked-use odds)', opposite_marginals())
    print('filtered and rewarded K4 (sites, full marked-use, full marked-omission)', filtered_mark())
    print('quadrangulations (faces, cuts, successful and total conditional named colorings)', octagons())
