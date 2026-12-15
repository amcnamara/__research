"""Recognize the three partitions, price raw clause loss and reconstruct a rainbow witness."""

from collections import Counter, defaultdict
from itertools import combinations

import networkx as nx

from compact_sat_words_from_three_row_cores import ThreeRowSource, mode_rows
from implication_pair_selection import solve_binary


def buckets(triples, edges, coordinate):
    groups = defaultdict(list)
    for e in sorted(edges):
        groups[triples[e][coordinate]].append(e)
    return groups


def printed_rows(q, triples):
    if not q or any(set(g) != set(range(q)) or any(len(ids) != 3 for ids in g.values())
                    for g in (buckets(triples, range(len(triples)), j) for j in range(3))):
        raise ValueError("all three shores must have q elements of degree three")
    sites = [tuple(range(3*i+1, 3*i+4)) for i in range(len(triples))]
    rows = [r for s in sites for r in mode_rows(*s)]
    for j in (0, 1):
        for group in buckets(triples, range(len(triples)), j).values():
            rows.append(tuple(sites[e][0] for e in group))
    for group in buckets(triples, range(len(triples)), 2).values():
        for i, e in enumerate(group):
            rows.append((sites[e][1], sites[e][2], sites[group[(i+1) % 3]][1]))
        rows.append(tuple(sites[e][2] for e in group))
    return tuple(rows)


class RainbowSource:
    def __init__(self, rows, *, allow_disconnected=False):
        self.source = ThreeRowSource(rows)
        site_index = {}
        self.local = []
        for i, core in enumerate(self.source.cores):
            if any(core.signs[2*j] != core.signs[2*j+1] for j in range(3)):
                raise ValueError("each exterior site needs a consistent polarity")
            switch = sum((1-core.signs[2*j]) << j for j in range(3))
            legal = {x ^ switch for x in core.legal}
            rare = next((1 << j for j in range(3)
                         if legal == {x for x in range(8) if not x & (1 << j) or x == 1 << j}), None)
            if rare is None:
                raise ValueError("expected one rare site and two majority sites")
            self.local.append((rare, switch))
            for j, v in enumerate(core.sites):
                site_index[v] = i, (1 << j == rare)
        rare_rows = defaultdict(list)
        colored = nx.Graph()
        patterns = []
        for index, row in enumerate(self.source.outside):
            tokens = [site_index[abs(v)] for v in row]
            cores = tuple(c for c, _ in tokens)
            if all(r for _, r in tokens):
                for c in cores:
                    rare_rows[c].append(index)
            elif not any(r for _, r in tokens):
                colored.add_edges_from(combinations(cores, 2))
                patterns.append(cores)
            else:
                raise ValueError("mixed rare/majority row")
        xy = nx.MultiGraph()
        for i in range(len(self.local)):
            endpoints = rare_rows[i]
            if len(endpoints) != 2 or endpoints[0] == endpoints[1]:
                raise ValueError("the two rare occurrences need distinct numbered rows")
            xy.add_edge(*endpoints, key=i)
        if not allow_disconnected and not nx.is_connected(xy):
            raise ValueError("expected a connected cubic bipartite rare-row graph")
        if set(dict(xy.degree()).values()) != {3} or not nx.is_bipartite(xy):
            raise ValueError("expected a cubic bipartite rare-row graph")
        # Each connected component may swap these two colours. This preserves
        # the actual rows, but not every caller accepts a disconnected graph.
        side = nx.bipartite.color(xy)
        order = [{r: j for j, r in enumerate(sorted(r for r in xy if side[r] == v))} for v in (0,1)]
        colors = sorted(sorted(c) for c in nx.connected_components(colored))
        z_of = {c: z for z, group in enumerate(colors) for c in group}
        rows_by_color = defaultdict(list)
        for cores in patterns:
            rows_by_color[z_of[cores[0]]].append(cores)
        for z, group in enumerate(colors):
            local = rows_by_color[z]
            expected = Counter(frozenset(p) for p in combinations(group, 2))
            expected[frozenset(group)] += 1
            if len(group) != 3 or Counter(map(frozenset, local)) != expected:
                raise ValueError("expected three pair penalties and a triple on each color")
        self.q = len(colors)
        self.triples = []
        for i in range(len(self.local)):
            x, y = sorted(rare_rows[i], key=side.get)
            self.triples.append((order[0][x], order[1][y], z_of[i]))
        self.triples = tuple(self.triples)

    def old_word(self, selected, *, pay=True):
        """Fix all rare bits and minimize the literal row cost if pay is enabled."""
        selected = set(selected)
        paid = {e for group in buckets(self.triples, selected, 2).values() for e in group[1:]} if pay else set()
        word = {}
        for i, ((rare, switch), core) in enumerate(zip(self.local, self.source.cores, strict=True)):
            mask = 7 if i in paid else rare if i in selected else 7 ^ rare
            raw = mask ^ switch
            word.update((v, raw >> j & 1) for j, v in enumerate(core.sites))
        return word

    def price(self, selected):
        selected = set(selected)
        return 2*self.q+len(selected)-sum(len({self.triples[e][j] for e in selected}) for j in range(3))

    def label_price(self, selected):
        """Minimum multiplicity-weighted distance to common legal labels at fixed rare bits."""
        selected = set(selected)
        full_colors = sum(len(es) == 3 for es in buckets(self.triples, selected, 2).values())
        return self.price(selected) + 2*full_colors

    def trim_full_colors(self, selected):
        """Return a core-clean selection with label distance at most 3/2 of the input price."""
        selected = set(selected)
        for group in buckets(self.triples, selected, 2).values():
            if len(group) == 3:
                selected.remove(group[-1])
        return selected


def extract_matching(triples, selected):
    """Round a selection of rare bits to a three-dimensional matching."""
    selected = set(selected)
    incident = [buckets(triples, selected, j) for j in range(3)]
    counts = [Counter({v: len(es) for v, es in shore.items()}) for shore in incident]
    for e in sorted(selected):
        if sum(counts[j][v] == 1 for j, v in enumerate(triples[e])) <= 1:
            selected.remove(e)
            for j, v in enumerate(triples[e]):
                counts[j][v] -= 1
    owners = [{v: next((e for e in es if e in selected), None) for v, es in shore.items()}
              for shore in incident]
    return {e for e in selected if all(owners[j][v] == e for j, v in enumerate(triples[e]))}


def projection(triples, edges, left, right):
    graph = nx.Graph()
    for e in sorted(edges):
        a, b = triples[e][left], ~triples[e][right]
        graph.add_edge(a, b, edge=e)
    first = {v for v in graph if v >= 0}
    matching = nx.bipartite.maximum_matching(graph, top_nodes=first)
    if len(matching) != len(graph):
        return None, set()
    cycles = nx.DiGraph()
    cycles.add_edges_from((a, matching[b]) for a in first for b in graph[a])
    component = {a: i for i, c in enumerate(nx.strongly_connected_components(cycles)) for a in c}
    allowed = {e for e in edges if component[triples[e][left]] == component[matching[~triples[e][right]]]}
    return {graph[a][matching[a]]["edge"] for a in first}, allowed


def cycle_word(triples, first, second, left=0, right=1):
    """Exact rainbow feasibility among the alternating cycles of two disjoint perfect matchings."""
    if first & second:
        raise ValueError("supply disjoint matching edge sets")
    z = 3-left-right
    graph = nx.Graph()
    for e in first | second:
        graph.add_edge(triples[e][left], ~triples[e][right])
    component = {v: i for i, c in enumerate(nx.connected_components(graph), 1) for v in c}
    count = max(component.values(), default=0)
    literals = {e: component[triples[e][left]]*(1 if e in first else -1) for e in first|second}
    clauses = [(-literals[e], -literals[f]) for group in buckets(triples, first|second, z).values()
               for e, f in combinations(group, 2)]
    truth = solve_binary(count, clauses)
    if truth is None:
        return None
    return {e for e, v in literals.items() if (abs(v) in truth) == (v > 0)}


def _small(triples, edges):
    groups = buckets(triples, edges, 0)
    keys = sorted(groups, key=lambda a: len(groups[a]))

    def search(index, used_y, used_z):
        if index == len(keys):
            return set()
        for e in groups[keys[index]]:
            _, y, z = triples[e]
            if y not in used_y and z not in used_z:
                suffix = search(index+1, used_y | {y}, used_z | {z})
                if suffix is not None:
                    return suffix | {e}
        return None
    return search(0, set(), set())


def rainbow_word(triples, q):
    """Return a certified perfect matching or None if these polynomial tests find none."""
    active = set(range(len(triples)))
    live = [set(range(q)) for _ in range(3)]
    forced = set()
    removed = 0
    while active:
        groups = [buckets(triples, active, j) for j in range(3)]
        if any(g.keys() != l for g, l in zip(groups, live, strict=True)):
            return None
        singles = {ids[0] for g in groups for ids in g.values() if len(ids) == 1}
        if singles:
            sites = [{triples[e][j] for e in singles} for j in range(3)]
            if any(len(s) != len(singles) for s in sites):
                return None
            for j in range(3):
                live[j] -= sites[j]
                active -= {f for s in sites[j] for f in groups[j][s]}
            forced.update(singles)
            continue
        permitted = active.copy()
        for a, b in combinations(range(3), 2):
            matching, allowed = projection(triples, active, a, b)
            if matching is None:
                return None
            permitted &= allowed
        # A pinned triple cannot isolate any other live coordinate in any shore.
        for e in permitted.copy():
            t = triples[e]
            touched = {f for j in range(3) for f in groups[j][t[j]]}
            if any(all(k in touched for k in groups[j][triples[f][j]])
                   for f in touched for j in range(3) if triples[f][j] != t[j]):
                permitted.remove(e)
        if permitted == active:
            break
        removed += len(active)-len(permitted)
        active = permitted
    if any(live) and not active:
        return None
    components = nx.Graph()
    for e in active:
        components.add_edges_from((("e", e), (j, triples[e][j])) for j in range(3))
    selected = set(forced)
    binary = 0
    for component in nx.connected_components(components):
        edges = {v for tag, v in component if tag == "e"}
        sizes = [sum(tag == j for tag, _ in component) for j in range(3)]
        if len(set(sizes)) != 1:
            return None
        found = _small(triples, edges) if sizes[0] <= 4 else None
        if found is None:
            for a, b in combinations(range(3), 2):
                degrees = {len(ids) for j in (a,b) for ids in buckets(triples, edges, j).values()}
                if degrees not in ({2}, {3}):
                    continue
                remaining = set(edges)
                pool = []
                for _ in range(next(iter(degrees))):
                    matching, _ = projection(triples, remaining, a, b)
                    if matching is None:
                        break
                    pool.append(matching)
                    remaining -= matching
                for first, second in combinations(pool, 2):
                    found = cycle_word(triples, first, second, a, b)
                    if found is not None:
                        binary += 1
                        break
                if found is not None:
                    break
        if found is None:
            return None
        selected.update(found)
    assert len(selected) == q and all(len({triples[e][j] for e in selected}) == q for j in range(3))
    return selected, (removed, len(forced), binary)


TABLE = ((0, 1, 2), (1, 0, 0), (2, 2, 1))


def cubic_regularization(q, triples):
    """Preserve the matching deficit exactly and make XY simple, cubic and connected."""
    triples = tuple(triples)
    if not q or any(set(g) != set(range(q)) or max(map(len, g.values())) > 3
                    for g in (buckets(triples, range(len(triples)), j) for j in range(3))):
        raise ValueError("expected nonempty equal shores with degrees one to three")
    n = q+len(triples)
    expanded = []
    for i, (x, y, z) in enumerate(triples, q):
        expanded.extend(((x, i, z), (i, i, i), (i, y, i)))
    degree = [Counter(t[j] for t in expanded) for j in range(3)]
    xy = nx.Graph()
    xy.add_edges_from((x, ~y) for x, y, _ in expanded)
    reps = [[], []]
    for component in sorted(nx.connected_components(xy), key=min):
        for j in range(2):
            nodes = [v if j == 0 else ~v for v in component if (v >= 0) == (j == 0)]
            vertex = min(v for v in nodes if degree[j][v] < 3)
            reps[j].append(vertex)
            degree[j][vertex] += 1
    stubs = [[v for v in range(n) for _ in range(3-degree[j][v])] for j in range(3)]
    stubs[0] = reps[0]+stubs[0]
    stubs[1] = reps[1][1:]+reps[1][:1]+stubs[1]
    assert all(len(s) == 3*q for s in stubs)
    for i, (x, y, z) in enumerate(zip(*stubs, strict=True)):
        start = n+3*i
        expanded.extend((start+a, start+b, start+TABLE[a][b]) for a in range(3) for b in range(3)
                        if (a,b) != (0,0))
        expanded.extend(((x, start, start), (start, y, z)))
    return n+9*q, tuple(expanded)
