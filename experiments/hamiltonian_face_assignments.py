"""Exact controls for Hamiltonian cycles as squarefree face loads in a planar dimer."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod

from counting_seed_exchanges import determinant
from prescribed_planar_hamilton_edges import PlaneMap
from selecting_nonseparating_matchings import matchings, neighbors
from seeded_cycle_multiplicities import Graph


def prism(k):
    faces = [list(range(k)), list(range(2*k - 1, k - 1, -1))]
    faces.extend([[i, i+k, (i+1) % k+k, (i+1) % k] for i in range(k)])
    return PlaneMap.simple(faces)


def edge_faces(p, e):
    return tuple(f for f, _, _ in p.sides[e])


def all_matchings(p):
    edge_id = {tuple(sorted(e)): i for i, e in enumerate(p.endpoints)}
    adj = neighbors(p.endpoints, p.vertices)
    return [frozenset(edge_id[e] for e in m) for m in matchings(adj, set(p.vertices))]


def regions(p, matching):
    dual = {i: [] for i in range(len(p.faces))}
    for e in matching:
        f, g = edge_faces(p, e)
        dual[f].append((g, e))
        dual[g].append((f, e))
    unseen = set(dual)
    result = []
    while unseen:
        start = unseen.pop()
        todo = [start]
        faces, edges = {start}, set()
        while todo:
            for g, e in dual[todo.pop()]:
                edges.add(e)
                if g in unseen:
                    unseen.remove(g)
                    faces.add(g)
                    todo.append(g)
        result.append((faces, edges))
    return result


def tile_profile(p, matching, holes):
    edges = sorted(matching)
    available = [set(edge_faces(p, e)) - holes for e in edges]
    tilings = []
    for assignment in product(*available):
        if len(set(assignment)) == len(edges):
            tilings.append(frozenset(zip(edges, assignment)))
    # A partial matching may skip an edge that has no available face.
    best = max(len(set(a) - {None})
               for a in product(*(choices or {None} for choices in available)))
    return tilings, len(edges) - best


def orientation(p):
    sign = [1] * len(p.endpoints)
    parent = {0: None}
    todo = [0]
    for f in todo:
        for _, e in p.faces[f]:
            g, = set(edge_faces(p, e)) - {f}
            if g not in parent:
                parent[g] = e
                todo.append(g)

    def agrees(face):
        return sum((p.endpoints[e][0] == v) == (sign[e] == 1)
                   for v, e in p.faces[face]) % 2
    for f in reversed(todo[1:]):
        if not agrees(f):
            sign[parent[f]] *= -1
    assert all(agrees(f) for f in todo)
    return sign


def check_evaluations(p, match):
    signs = orientation(p)
    for holes in map(set, combinations(range(len(p.faces)), 2)):
        for signed in (False, True):
            z = [0 if f in holes else (f+1) * (-1 if signed and f % 2 else 1)
                 for f in range(len(p.faces))]
            weights = [sum(z[f] for f in edge_faces(p, e)) for e in range(len(signs))]
            exact = sum(prod(weights[e] for e in m) for m in match)
            matrix = [[0] * len(p.vertices) for _ in p.vertices]
            for e, (u, v) in enumerate(p.endpoints):
                matrix[u][v] = signs[e] * weights[e]
                matrix[v][u] = -matrix[u][v]
            assert determinant(matrix) == exact**2


def check_board(p):
    match = all_matchings(p)
    all_edges = frozenset(range(len(p.endpoints)))
    hamilton = list(Graph(len(p.vertices), p.endpoints).cycles())
    count = one_short = 0
    anchored = {}
    for holes in map(set, combinations(range(len(p.faces)), 2)):
        tilings = []
        for m in match:
            reg = regions(p, m)
            actual, loss = tile_profile(p, m, holes)
            ranks = [(len(es)-len(fs)+1, len(fs & holes)) for fs, es in reg]
            expected = 2**sum(r == 1 for r, _ in ranks) if all(r+h == 1 for r, h in ranks) else 0
            assert len(actual) == expected
            assert loss == sum(r == h == 0 for r, h in ranks)
            tilings.extend(actual)
            count += 1
        anchors = [e for e in all_edges if set(edge_faces(p, e)) == holes]
        for a in anchors:
            asserted = [all_edges - {e for e, _ in table} for table in tilings]
            assert Counter(asserted) == Counter(h for h in hamilton if a in h)
            anchored[a] = tilings
    # Test the actual replacement on every ordered seed-edge neighborhood.
    for h in hamilton:
        for e in h:
            for u, v in (p.endpoints[e], p.endpoints[e][::-1]):
                a, = [i for i in h if i != e and u in p.endpoints[i]]
                g, = set(edge_faces(p, e)) - set(edge_faces(p, a))
                tiling, = [t for t in anchored[a] if {j for j, _ in t} == all_edges-h]
                touched = {(j,f) for j,f in tiling if f == g or {u,v}.intersection(p.endpoints[j])}
                assert len(touched) == 2
                new = (tiling-touched) | {(e, g)}
                occupied = [site for j,f in new for site in (*p.endpoints[j], ~f)]
                assert len(occupied) == len(set(occupied)) == len(tiling)*3-3
                has_target = any((e, g) in t for t in anchored[a])
                assert has_target == any(e not in alt for alt in hamilton)
                one_short += 1
    return count, one_short


def check_owner_maps(p):
    a = 0
    holes = set(edge_faces(p, a))
    faces = [f for f in range(len(p.faces)) if f not in holes]
    options = [[v for v, _ in p.faces[f]] for f in faces]
    possible, completions = 0, 0
    for assigned in product(*options):
        owners = set(assigned)
        if len(owners) != len(assigned):
            continue
        possible += 1
        remaining = set(p.vertices) - owners
        graph = {r: [] for r in remaining}
        choices = []
        for f, u in zip(faces, assigned):
            nodes = [v for v, _ in p.faces[f]]
            j = nodes.index(u)
            choices.append(sorted({nodes[j-1], nodes[(j+1) % len(nodes)]} & remaining))
        for i, targets in enumerate(choices):
            for r in targets:
                graph[r].append((targets[-1] if r == targets[0] else targets[0], i))
        expected = int(all(choices))
        unseen = set(remaining)
        while unseen:
            todo = [unseen.pop()]
            sites, ids = 0, set()
            while todo:
                sites += 1
                for v, i in graph[todo.pop()]:
                    ids.add(i)
                    if v in unseen:
                        unseen.remove(v)
                        todo.append(v)
            if len(ids) != sites:
                expected = 0
            elif not any(len(choices[i]) == 1 for i in ids):
                expected *= 2
        actual = sum(len(set(x)) == len(assigned) for x in product(*choices))
        assert actual == expected
        completions += actual
    cycles = Graph(len(p.vertices),p.endpoints).cycles()
    assert completions == 2**len(faces)*sum(a in h for h in cycles)
    return possible


def check_prism_pole():
    p = prism(6)
    cap = 0
    ports = {e for e, ends in enumerate(p.endpoints) if cap in ends}
    roots = {f for e in ports for f in edge_faces(p, e)}
    all_edges = set(range(len(p.endpoints)))
    groups = defaultdict(list)
    for h in Graph(len(p.vertices),p.endpoints).cycles():
        omitted, = ports - h
        # Include the three exterior faces as distinct roots.
        forest = all_edges-h-ports
        regs = regions(p, forest)
        assert len(regs) == 3
        parent = {}
        for faces, edges in regs:
            root, = faces & roots
            assert len(edges) == len(faces)-1
            todo = [root]
            parent[root] = None
            for f in todo:
                for e in edges:
                    if f not in edge_faces(p,e):
                        continue
                    g, = set(edge_faces(p,e)) - {f}
                    if g not in parent:
                        parent[g] = f
                        todo.append(g)
        groups[p.endpoints[omitted]].append(parent)
    rug = groups[(0,6)]
    assert sorted(map(len,groups.values())) == [2,2,4]
    assert 4 not in roots and 5 not in roots  # S_2 and S_3
    assert any(p[5] == 4 for p in rug) and any(p[4] == 5 for p in rug)
    return len(rug)


def trade_data(p, holes, seed):
    def sites(tile):
        e, f = tile
        return (*p.endpoints[e], ~f)
    tiles = {(e, f) for e in range(len(p.endpoints)) for f in edge_faces(p, e) if f not in holes}
    occupied = {s: t for t in seed for s in sites(t)}
    across, single, cross = {}, {}, set()
    for t in tiles - seed:
        by_old = defaultdict(list)
        for s in sites(t):
            by_old[occupied[s]].append(s)
        if len(by_old) == 3:
            cross.add(t)
            single[t] = sites(t)
        else:
            (host, pair), (_, lone) = sorted(by_old.items(), key=lambda entry: -len(entry[1]))
            missing, = set(sites(host)) - set(pair)
            assert (host, missing) not in across
            across[host, missing] = t
            single[t] = lone
    return tiles, sites, occupied, across, single, cross


def close_trade(data, seed, mark, sources, sinks):
    _, sites, occupied, across, single, cross = data
    if mark in cross and mark not in sources:
        return None
    todo = list(set(sources) | {mark})
    used, changed, selected = set(), set(), set()
    while todo:
        t = todo.pop()
        if t in selected:
            continue
        needed = sites(t)
        if used.intersection(needed):
            return None
        selected.add(t)
        used.update(needed)
        changed.update(occupied[s] for s in needed)
        for s in single[t]:
            old = occupied[s]
            if old not in sinks:
                following = across.get((old, s))
                if following is None:
                    return None
                todo.append(following)
    result = selected | (seed - changed)
    if len(result) == len(seed):
        return result
    return None


def check_transversal_trades(p):
    totals = Counter()
    all_match = all_matchings(p)
    for anchor in range(len(p.endpoints)):
        holes = set(edge_faces(p, anchor))
        full = [t for m in all_match for t in tile_profile(p, m, holes)[0]]
        for seed in full:
            data = trade_data(p, holes, seed)
            tiles, sites, occupied, _, _, cross = data
            for result in full:
                old = set(seed - result)
                # Group new/old match edges by vertex links, then connect by face links.
                new = result - seed
                at_new = {s: t for t in new for s in sites(t)}
                vertex_part = {}
                parts = []
                for t in old:
                    if t in vertex_part:
                        continue
                    part = {t}
                    todo = [t]
                    while todo:
                        item = todo.pop()
                        opposite = at_new if item in old else occupied
                        for s in sites(item)[:2]:
                            step = opposite[s]
                            if step not in part:
                                part.add(step)
                                todo.append(step)
                    for item in part:
                        vertex_part[item] = len(parts)
                    parts.append(part)
                links = [set() for part in parts]
                for t in new:
                    i, j = vertex_part[t], vertex_part[occupied[sites(t)[2]]]
                    links[i].add(j)
                    links[j].add(i)
                unseen = set(range(len(parts)))
                while unseen:
                    todo = [unseen.pop()]
                    component = set(todo)
                    while todo:
                        reached = unseen & links[todo.pop()]
                        unseen -= reached
                        component |= reached
                        todo.extend(reached)
                    q = sum(len(parts[i]) > 2 for i in component)
                    b = sum(len(parts[i] & cross) for i in component)
                    assert q <= 1 or b >= q
                    totals['multiple-cycle components'] += q >= 2
            for mark in tiles - seed:
                possible = [len(cross & t) for t in full if mark in t]
                minimum = min(possible, default=len(seed)+1)
                for budget in range(2):
                    answer = None
                    for b in range(budget+1):
                        for sources in combinations(cross, b):
                            for sinks in combinations(seed, b):
                                answer = close_trade(data, seed, mark, sources, sinks)
                                if answer is not None:
                                    break
                            if answer is not None:
                                break
                        if answer is not None:
                            break
                    assert (answer is not None) == (minimum <= budget)
                    if answer is not None:
                        assert answer in full and mark in answer and len(answer & cross) <= budget
                    totals['marked budget tests'] += 1
                totals['pure target trades'] += minimum == 0
                totals['targets needing branching'] += 1 <= minimum <= len(seed)
    return totals


if __name__ == '__main__':
    boards = [prism(k) for k in range(3,7)]
    totals = [check_board(p) for p in boards]
    check_evaluations(boards[0], all_matchings(boards[0]))
    check_evaluations(boards[-1], all_matchings(boards[-1]))
    print('Region/face choices and one-tile repairs:', tuple(map(sum, zip(*totals))))
    print('First-endpoint maps on prisms 3 and 4:', [check_owner_maps(p) for p in boards[:2]])
    print('Rung-omitting prism paths and opposite internal parent choices:', check_prism_pole())
    totals = sum((check_transversal_trades(p) for p in boards[:3]), Counter())
    print('Face trades checked against every tiling on three prisms:', dict(totals))
