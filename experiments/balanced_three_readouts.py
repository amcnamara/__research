"""Independent finite comparisons for the arbitrary-support three-readout results."""

from collections import deque
from itertools import combinations, permutations, product
from random import Random


def xor(xs):
    value = 0
    for x in xs:
        value ^= x
    return value


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def det(x, y):
    return int(bool(x and y and x != y))


def make_graph(n, edges):
    result = [0] * n
    for i, j in edges:
        result[i] |= 1 << j
        result[j] |= 1 << i
    return tuple(result)


def restrict(graph, active):
    return tuple(row & active if active >> i & 1 else 0 for i, row in enumerate(graph))


def lc(graph, v):
    a = graph[v]
    return tuple((row ^ a ^ (1 << i)) if a >> i & 1 else row for i, row in enumerate(graph))


def legal(graph, s):
    return all(not det(c, xor(s[j] for j in bits(row))) for c, row in zip(s, graph))


def parity(s, indices):
    return xor(s[j] for j in indices)


def shadow(s, sets):
    a, b, c = [parity(s, indices) for indices in sets]
    return det(a, b) + 2*det(b, c) + 4*det(c, a)


def full_words(graph):
    n = len(graph)
    # One representative suffices for each two-plane, with the zero shadow separately.
    images = [sum(((x & row).bit_count() % 2) << i for i, row in enumerate(graph))
              for x in range(1 << n)]
    return [tuple(((u >> i) & 1) + 2*((v >> i) & 1) for i in range(n))
            for u in range(1, 1 << n) for v in range(u + 1, 1 << n)
            if v < (u ^ v) and (u & images[v]) == (v & images[u])]


def shortest(graph, sources, goals, allowed):
    goals = set(goals)
    prev = {u: None for u in sources if allowed >> u & 1}
    queue = deque(prev)
    while queue:
        v = queue.popleft()
        if v in goals:
            path = []
            while v is not None:
                path.append(v)
                v = prev[v]
            return path[::-1]
        for u in bits(graph[v] & allowed):
            if u not in prev:
                queue.append(u)
                prev[u] = v
    return None


def sparse(graph, roots):
    for colors in product((1, 2, 3), repeat=3):
        if len(set(colors)) == 1:
            continue
        s = [0] * len(graph)
        for i, c in zip(roots, colors):
            s[i] = c
        if legal(graph, s):
            return s
    return None


def undo(s, history):
    for i, neighbors in reversed(history):
        s[i] ^= xor(s[j] for j in bits(neighbors))
    return s


def try_roots(graph, roots, unmarked):
    active = sum(1 << i for i in roots) | unmarked
    graph = restrict(graph, active)
    s = sparse(graph, roots)
    if s is not None:
        return s
    history = []
    while True:
        last = next((i for i in bits(unmarked)
                     if sum((graph[i] >> j) & 1 for j in roots) >= 2), None)
        if last is not None:
            history.append((last, graph[last]))
            s = sparse(lc(graph, last), roots)
            assert s is not None
            return undo(s, history)
        paths = [shortest(graph, bits(graph[a] & unmarked), bits(graph[b] & unmarked), unmarked)
                 for a, b in combinations(roots, 2)]
        paths = [p for p in paths if p is not None]
        if not paths:
            return None
        i = min(paths, key=len)[0]
        history.append((i, graph[i]))
        active ^= 1 << i
        unmarked ^= 1 << i
        graph = restrict(lc(graph, i), active)


def disjoint(graph, groups):
    n = len(graph)
    assert all(groups)
    marked = sum(1 << v for group in groups for v in group)
    zeros = ((1 << n) - 1) ^ marked
    for roots in product(*groups):
        s = try_roots(graph, roots, zeros)
        if s is not None:
            return s, "triple"
    a, b, c = [group[0] for group in groups]
    flags = {i: (graph[a] >> i) & 1 for i in groups[1] + groups[2]}
    flags.update((i, ((graph[b] >> i) & 1) ^ flags[b]) for i in groups[0])
    for left, right in combinations(groups, 2):
        for i, j in product(left, right):
            assert (flags[i] ^ flags[j]) == ((graph[i] >> j) & 1)
    pure = {value: next(g for g in groups if all(flags[i] == value for i in g))
            for value in (0, 1)}
    mixed = next(g for g in groups if g != pure[0] and g != pure[1])
    left = [i for i in mixed if flags[i] == 0]
    right = [i for i in mixed if flags[i] == 1]
    mask = zeros | sum(1 << i for i in mixed)
    path = shortest(graph, left, right, mask)
    if path is None:
        return None, "reject"
    assert all((zeros >> i) & 1 for i in path[1:-1])
    a, b = pure[0][0], pure[1][0]
    active = (1 << a) | (1 << b) | sum(1 << i for i in path)
    current = restrict(graph, active)
    history = []
    for i in path[1:-1]:
        history.append((i, current[i]))
        active ^= 1 << i
        current = restrict(lc(current, i), active)
    s = [0] * n
    s[a] = s[path[0]] = 1
    s[b] = s[path[-1]] = 2
    assert legal(current, s)
    return undo(s, history), "four-cycle"


def check_disjoint():
    rng = Random(386791)
    counts = dict.fromkeys(("triple", "four-cycle", "reject"), 0)

    def check(graph, layout, words):
        groups = tuple([i for i, label in enumerate(layout) if label == t] for t in (1, 2, 3))
        if not all(groups):
            return
        want = any(shadow(s, groups).bit_count() >= 2 for s in words)
        s, way = disjoint(graph, groups)
        assert want == (s is not None)
        if s is not None:
            assert legal(graph, s) and shadow(s, groups).bit_count() >= 2
            aggregate = [parity(s, group) for group in groups]
            assert any((perm[aggregate[0]-1] & 1 and perm[aggregate[1]-1] & 2 and
                        perm[aggregate[2]-1] in (1,2)) for perm in permutations((1,2,3)))
        counts[way] += 1

    for n in (3, 4):
        pairs = list(combinations(range(n), 2))
        for g in range(1 << len(pairs)):
            graph = make_graph(n, (pair for j, pair in enumerate(pairs) if (g >> j) & 1))
            words = full_words(graph)
            for layout in product(range(4), repeat=n):
                check(graph, layout, words)
    for n in range(5, 9):
        for _ in range(70):
            graph = make_graph(n, (pair for pair in combinations(range(n), 2) if rng.randrange(2)))
            words = full_words(graph)
            for _ in range(12):
                check(graph, [rng.randrange(4) for _ in range(n)], words)
    for n in range(4, 13):
        # 0 and 1 are pure types, 2 and 3 mixed representatives, others unmarked.
        route = [2] + list(range(4, n)) + [3]
        edges = [(0,1),(1,2),(0,3)] + list(zip(route, route[1:]))
        graph = make_graph(n, edges)
        s, way = disjoint(graph, ([0],[1],[2,3]))
        assert way == "four-cycle" and legal(graph, s)
        assert shadow(s, ([0],[1],[2,3])).bit_count() >= 2
        counts[way] += 1
    return counts


def basis(vectors):
    pivots = {}
    for x in vectors:
        while x:
            lead = x.bit_length()
            if lead not in pivots:
                pivots[lead] = x
                break
            x ^= pivots[lead]
    return len(pivots)


def check_span():
    count = 0
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for g in range(1 << len(pairs)):
            graph = make_graph(n, [e for j,e in enumerate(pairs) if g >> j & 1])
            words = full_words(graph)
            wedge = [sum(det(s[i],s[j]) << z for z,(i,j) in enumerate(pairs)) for s in words]
            incidence = [(1 << i) ^ (1 << j) for z,(i,j) in enumerate(pairs) if g >> z & 1]
            assert basis(wedge) + basis(incidence) == len(pairs)
            count += 1
    graph = make_graph(4, [(0,3),(3,2),(2,1)])
    for masks, values in (((4,8,11), {0,2,4}), ((1,8,2), {0,2,4,6})):
        sets = [list(bits(m)) for m in masks]
        assert {0} | {shadow(s,sets) for s in full_words(graph)} == values
    return count


def check_overlaps():
    types = [t for t in combinations(range(1, 8), 3)
             if basis(t) == 3 and (t[0] & t[1] & t[2]) == 0]
    assert len(types) == 16
    # Precompute the exterior coordinate change for every exterior 3-vector.
    transforms = {}
    for t in types:
        images = {}
        for c in product(range(4), repeat=3):
            w = shadow(c, [[0], [1], [2]])
            groups = [[j for j, x in enumerate(t) if x >> i & 1] for i in range(3)]
            val = shadow(c, groups)
            assert images.setdefault(w, val) == val
        assert len(set(images.values())) == 8
        transforms[t] = images
    cycle = make_graph(4, [(0,1),(1,2),(2,3),(3,0)])
    cycle_w = {shadow(s, [[0],[1],[2,3]]) for s in full_words(cycle)}
    assert cycle_w == {2,3,4,5,7}
    for image in transforms.values():
        assert any(image[w].bit_count() >= 2 for w in cycle_w)
    rng = Random(841)
    total = 0
    for n in range(3, 8):
        for _ in range(45):
            graph = make_graph(n, (e for e in combinations(range(n),2) if rng.randrange(2)))
            layout = [1,2,3] + [rng.randrange(4) for _ in range(n-3)]
            groups = tuple([i for i, c in enumerate(layout) if c == g] for g in (1,2,3))
            actual = {0} | {shadow(s, groups) for s in full_words(graph)}
            _, reason = disjoint(graph, groups)
            if reason == 'reject':
                # Every actual direction is axial at structural rejection; the span
                # therefore recovers the full list on this branch.
                assert actual <= {0,1,2,4}
            for image in transforms.values():
                if reason != 'reject':
                    assert any(image[w].bit_count() >= 2 for w in actual)
                total += 1
    return total


def exact_shadow(graph, labels):
    masks = [[i for i, z in enumerate(labels) if z >> t & 1] for t in range(3)]
    return {0} | {shadow(s, masks) for s in full_words(graph)}


def universal_pivot(graph, labels, v, w):
    n = len(graph)
    keep = ((1 << n) - 1) ^ (1 << v)
    delete = list(labels)
    delete[v] = 0
    middle = [z ^ (labels[v] if graph[v] >> i & 1 else 0) for i,z in enumerate(delete)]
    edge_graph = lc(lc(lc(graph, v), w), v)
    last = [z ^ (labels[v] if graph[w] >> i & 1 else 0) ^
            (labels[w] if graph[v] >> i & 1 else 0) for i,z in enumerate(labels)]
    last[v], last[w] = 0, labels[v]
    answer = set()
    for g, z in ((graph, delete), (lc(graph, v), middle), (edge_graph, last)):
        assert basis(z) <= 2
        answer |= exact_shadow(restrict(g, keep), z)
    return answer


def check_pivot():
    rng = Random(92943)
    all_bases = [t for t in combinations(range(1,8),3) if basis(t) == 3]
    excluded = [t for t in all_bases if t[0] & t[1] & t[2] and
                not any(all((a | b) == 7 for b in t if a != b) for a in t)]
    assert len(excluded) == 3
    cases = 0
    for n in range(3, 8):
        for t in all_bases:
            dominant = next((a for a in t if all((a | b) == 7 for b in t if b != a)), None)
            if dominant is None:
                continue
            a, b = [x for x in t if x != dominant]
            for _ in range(2):
                labels = [dominant, a, b] + [rng.choice((0,a,b)) for _ in range(n - 3)]
                edge_list = [(0,i) for i in range(1,n) if labels[i]] + [
                    (i,j) for i,j in combinations(range(1,n),2) if rng.randrange(2)]
                graph = make_graph(n, edge_list)
                assert universal_pivot(graph, labels, 0, 1) == exact_shadow(graph, labels)
                cases += 1
    return cases


def zero_components(graph, labels):
    unseen = {i for i, z in enumerate(labels) if not z}
    components = []
    while unseen:
        start = unseen.pop()
        stack = [start]
        component = {start}
        touching = set()
        while stack:
            v = stack.pop()
            for w in bits(graph[v]):
                if labels[w]:
                    touching.add(w)
                elif w in unseen:
                    unseen.remove(w)
                    component.add(w)
                    stack.append(w)
        components.append((sum(1 << v for v in component), touching))
    return components


def shorten(graph, path):
    active = (1 << len(graph)) - 1
    for v in path[1:-1]:
        active ^= 1 << v
        graph = restrict(lc(graph,v), active)
    return graph


def accepts(graph, labels):
    return any(w.bit_count() >= 2 for w in exact_shadow(graph, labels))


def last_base(graph, labels, stages):
    aa, bb, cc = ([i for i, z in enumerate(labels) if z == t] for t in (1,3,5))
    components = zero_components(graph, labels)

    def helper(left, right):
        for component, touching in components:
            a = next((v for v in left if v in touching), None)
            b = next((v for v in right if v in touching), None)
            if a is not None and b is not None:
                path = shortest(graph, bits(graph[a] & component), bits(graph[b] & component), component)
                return [a] + path + [b]
        return None

    if any(not ((graph[b] >> c) & 1) for b in bb for c in cc) or helper(bb,cc):
        stages.add('pair')
        return True

    def short_witness(g):
        for b,c in product(bb,cc):
            for a in aa:
                if not ((g[a] >> b) & 1 or (g[a] >> c) & 1):
                    return True
            for a,d in combinations(aa,2):
                x = ((g[a] >> b) & 1) + 2*((g[a] >> c) & 1)
                y = ((g[d] >> b) & 1) + 2*((g[d] >> c) & 1)
                if (3 in (x,y) and x != y) or ({x,y} == {1,2} and (g[a] >> d) & 1):
                    return True
        return False

    if short_witness(graph):
        stages.add('short')
        return True
    deficient_b = any(any(not ((graph[b] >> a) & 1) for a in aa) for b in bb)
    deficient_c = any(any(not ((graph[c] >> a) & 1) for a in aa) for c in cc)
    ab, ac = helper(aa,bb), helper(aa,cc)
    if (deficient_c and ab) or (deficient_b and ac):
        path = ab if deficient_c and ab else ac
        assert short_witness(shorten(graph, path))
        stages.add('helper')
        return True
    if deficient_b and deficient_c:
        left = [a for a in aa if (graph[a] >> bb[0]) & 1]
        right = [a for a in aa if a not in left]
        route = helper(left, right)
        if route:
            assert short_witness(shorten(graph,route))
            stages.add('same-type helper')
            return True
        reps = [left[0],right[0],bb[0],cc[0]]
        stages.add('four modules')
        g = make_graph(4, ((i,j) for i,j in combinations(range(4),2) if graph[reps[i]] >> reps[j] & 1))
        return accepts(g, [labels[i] for i in reps])
    if not deficient_b and not deficient_c and ab and ac:
        stages.add('two helpers')
        return last_base(shorten(graph,ab), labels, stages)
    pure = cc if (deficient_b or (not deficient_c and not ac)) else bb
    representative = pure[0]
    omit = set(pure[1:])
    for component, touching in components:
        if touching & set(pure):
            assert touching <= set(pure)
            omit.update(bits(component))
    keep = [i for i in range(len(graph)) if i not in omit]
    g = make_graph(len(keep), ((i,j) for i,j in combinations(range(len(keep)),2)
                              if graph[keep[i]] >> keep[j] & 1))
    z = [labels[i] for i in keep]
    v, w = keep.index(representative), keep.index(aa[0])
    assert set(bits(g[v])) == {i for i,t in enumerate(z) if t and i != v}
    stages.add('pivot')
    return any(wedge.bit_count() >= 2 for wedge in universal_pivot(g, z, v, w))


def check_last():
    rng = Random(22261)
    stages = set()
    total = 0

    def check(graph, labels):
        nonlocal total
        assert last_base(graph, labels, stages) == accepts(graph, labels)
        total += 1

    for n in (3,4):
        pairs = list(combinations(range(n),2))
        for extra in ([None] if n == 3 else [0,1,3,5]):
            labels = [1,3,5] + ([] if extra is None else [extra])
            for mask in range(1 << len(pairs)):
                check(make_graph(n, [pair for j,pair in enumerate(pairs) if mask >> j & 1]), labels)
    for n in range(5,9):
        for _ in range(150):
            labels = [1,3,5] + [rng.choice((0,1,3,5)) for _ in range(n-3)]
            check(make_graph(n, [p for p in combinations(range(n),2) if rng.randrange(2)]), labels)
    # Force both complementary nonneighbor groups or both all-marked joins,
    # then add zero-only connections in every combination.
    labels = [1,1,3,5,0,0,0]
    for core in ([(0,2),(1,3),(2,3)], [(0,2),(0,3),(1,2),(1,3),(2,3)]):
        for mask in range(8):
            edges = list(core)
            for j,(a,b,h) in enumerate(((0,2,4),(1,3,5),(0,1,6))):
                if mask >> j & 1:
                    edges.extend([(a,h),(b,h)])
            check(make_graph(7,edges), labels)
    assert stages == {'pair','short','helper','same-type helper','four modules','two helpers','pivot'}
    # Exhaust the fixed-size pattern tables used in BT-THREE-TYPES.
    for x,y,aa,good in [(3,1,0,6),(3,1,1,6),(3,2,0,3),(3,2,1,3),(2,1,1,3)]:
        edges = [(2,3)] + ([(0,1)] if aa else [])
        edges += [(i,j+2) for i,bits_xy in enumerate((x,y)) for j in (0,1) if bits_xy >> j & 1]
        assert good in exact_shadow(make_graph(4,edges), [1,1,3,5])
    return total


if __name__ == "__main__":
    print("exact span, graphs through order five:", check_span())
    print("constructive disjoint-mask cases:", check_disjoint())
    print("overlapping-basis comparisons:", check_overlaps())
    print("exact three-branch pivot shadows:", check_pivot())
    print("last three type bases, all seven solver branches:", check_last())
