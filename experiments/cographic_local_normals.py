"""Cographic triple constraints, an Edmonds matcher, and small direct checks."""

from collections import deque
from functools import lru_cache
from itertools import combinations
from random import Random


def perfect_matching(graph):
    """Return mates in a perfect matching, or None."""
    return maximum_matching(graph, require_perfect=True)


def maximum_matching(graph, *, require_perfect=False):
    """Return maximum-cardinality mates, with -1 at each exposed vertex."""
    n = len(graph)
    if require_perfect and n % 2:
        return None
    mate = [-1] * n

    def augment(root):
        base = list(range(n))
        parent = [-1] * n
        even = [False] * n
        even[root] = True
        queue = deque([root])

        def trace_meet(i, j):
            seen = set()
            while True:
                i = base[i]
                seen.add(i)
                if mate[i] == -1:
                    break
                i = parent[mate[i]]
            while base[j] not in seen:
                j = parent[mate[base[j]]]
            return base[j]

        def trace_blossom(v, stop, inward, marked):
            while base[v] != stop:
                marked.update((base[v], base[mate[v]]))
                parent[v] = inward
                inward = mate[v]
                v = parent[mate[v]]

        while queue:
            v = queue.popleft()
            for u in graph[v]:
                if base[v] == base[u] or mate[v] == u:
                    continue
                if u == root or (mate[u] != -1 and parent[mate[u]] != -1):
                    meet = trace_meet(v, u)
                    marked = set()
                    trace_blossom(v, meet, u, marked)
                    trace_blossom(u, meet, v, marked)
                    for h, b in enumerate(base):
                        if b in marked:
                            base[h] = meet
                            if not even[h]:
                                even[h] = True
                                queue.append(h)
                elif parent[u] == -1:
                    parent[u] = v
                    if mate[u] == -1:
                        while u != -1:
                            v = parent[u]
                            prev = mate[v]
                            mate[v] = u
                            mate[u] = v
                            u = prev
                        return True
                    even[mate[u]] = True
                    queue.append(mate[u])
        return False

    for v in range(n):
        if mate[v] == -1 and not augment(v) and require_perfect:
            return None
    return mate


EVEN = (0, 3, 5, 6)


def cut_edges(edges, shore):
    return tuple(j for j, (a, b) in enumerate(edges) if (a in shore) != (b in shore))


def component(n, edges, blocked):
    reached = {0}
    queue = [0]
    adj = [[] for _ in range(n)]
    for j, (a, b) in enumerate(edges):
        if j not in blocked:
            adj[a].append(b)
            adj[b].append(a)
    while queue:
        for u in adj[queue.pop()]:
            if u not in reached:
                queue.append(u)
                reached.add(u)
    return frozenset(range(n)) - reached


def word(flow, ids):
    return sum(((flow >> j) & 1) << k for k, j in enumerate(ids))


def match_region(edges, shore, children, pins):
    """children contains (set of vertices, boundary triple, bitword table)."""
    owner = {v: ('vertex', v) for v in shore}
    for i, (part, _, _) in enumerate(children):
        for v in part:
            owner[v] = ('child', i)
    graph, flip, inside, incidences = [], {}, [], {}
    choices = {node: [] for node in owner.values()}

    def vertex():
        graph.append(set())
        return len(graph)-1

    def link(i, j):
        graph[i].add(j)
        graph[j].add(i)

    for e, (a, b) in enumerate(edges):
        if a == b:
            continue
        nodes = [owner[v] for v in (a, b) if v in owner]
        if len(nodes) == 2 and nodes[0] == nodes[1]:
            continue
        if not nodes:
            continue
        incidences[e] = []
        for node in nodes:
            h = vertex()
            incidences[e].append(h)
            choices[node].append((e, h))
            inside.append(node)
            flip[h] = 0
    for node, entries in choices.items():
        entries.sort()
        if node[0] == 'vertex':
            for (_, u), (_, v) in combinations(entries, 2):
                link(u, v)
        else:
            _, triple, table = children[node[1]]
            assert tuple(e for e, _ in entries) == triple
            base = next(iter(table))
            for j, (_, h) in enumerate(entries):
                flip[h] = base >> j & 1
            for other in table:
                if other != base:
                    u, v = [h for j, (_, h) in enumerate(entries) if (base^other) >> j & 1]
                    link(u, v)
    for e, ends in incidences.items():
        if e in pins:
            for h in ends:
                if pins[e] == flip[h]:
                    link(h, vertex())
        else:
            u, v = ends
            if flip[u] == flip[v]:
                link(u, v)
            else:
                middle = vertex()
                link(u, middle)
                link(v, middle)

    mate = perfect_matching(graph)
    if mate is None:
        return None
    flow = 0
    for e, ends in incidences.items():
        vals = []
        for h in ends:
            internal = mate[h] < len(inside) and inside[h] == inside[mate[h]]
            vals.append(int(internal) ^ flip[h])
        assert len(set(vals)) == 1
        flow |= vals[0] << e
    for _, triple, table in children:
        flow |= table[word(flow, triple)]
    return flow


def solve(n, edges, constraints, pin_requests):
    """A constraint pairs a sorted edge triple with its forbidden even word."""
    pins = {}
    for e, bit in pin_requests:
        if e in pins and pins[e] != bit:
            return None
        pins[e] = bit
    allowed = {}
    for triple, bad in constraints:
        allowed.setdefault(triple, set(EVEN)).discard(bad)
    root = frozenset(range(n))
    children = {root: []}
    triples = {}
    for triple, options in allowed.items():
        if not options:
            return None
        shore = component(n, edges, triple)
        assert cut_edges(edges, shore) == triple
        triples[shore] = triple
        children[shore] = []
    order = sorted(children, key=len)
    for shore in order[:-1]:
        container = next(s for s in order if shore < s)
        children[container].append(shore)
    tables = {}
    for shore in order:
        triple = triples.get(shore, ())
        options = allowed[triple] if triple else (0,)
        tables[shore] = {}
        for state in sorted(options):
            outside = {e: state >> j & 1 for j, e in enumerate(triple)}
            if any(e in pins and pins[e] != val for e, val in outside.items()):
                continue
            data = [(s, triples[s], tables[s]) for s in children[shore]]
            flow = match_region(edges, shore, data, pins | outside)
            if flow is not None:
                tables[shore][state] = flow
        if not tables[shore]:
            return None
    loops = sum((pins.get(i, 0) << i) for i, (a, b) in enumerate(edges) if a == b)
    return tables[root][0] | loops


def valid_flows(n, edges):
    return [mask for mask in range(1 << len(edges)) if all(
        sum(((mask >> i) & 1) * ((u == v) + (w == v)) for i, (u, w) in enumerate(edges)) % 2 == 0
        for v in range(n))]


def compare_blossom(rng):
    checked = 0
    for n in (0, 2, 4, 6, 8, 10):
        for _ in range(70):
            graph = [set() for i in range(n)]
            for a, b in combinations(range(n), 2):
                if rng.randrange(4) == 0:
                    graph[a].add(b)
                    graph[b].add(a)

            @lru_cache(None)
            def exact(mask):
                if not mask:
                    return True
                a = (mask & -mask).bit_length()-1
                return any(exact(mask ^ (1 << a) ^ (1 << b))
                           for b in graph[a] if (mask >> b) & 1)

            matching = perfect_matching(graph)
            assert (matching is not None) == exact((1 << n)-1)
            if matching is not None:
                assert all(matching[u] in graph[u] and matching[matching[u]] == u for u in range(n))
            checked += 1
    return checked


def expand_vertex(n, edges, v):
    """Replace a degree-three vertex by a triangle, keeping its external edge labels."""
    newer = list(edges)
    trio = (v, n, n+1)
    around = [j for j, uv in enumerate(edges) if v in uv]
    assert len(around) == 3
    for i, j in enumerate(around):
        a, b = edges[j]
        newer[j] = (trio[i] if a == v else a, trio[i] if b == v else b)
    return n+2, newer + [(trio[0], trio[1]), (trio[1], trio[2]), (trio[2], trio[0])]


def check_flows(rng):
    k4 = list(combinations(range(4), 2))
    expanded = expand_vertex(4, k4, 1)
    nested = expand_vertex(*expanded, 4)
    graphs = [(2, [(0, 1)]*3), (2, [(0, 1)]*3+[(1, 1)]),
              (4, k4), (5, list(combinations(range(5), 2))),
              (6, [(a, b) for a in range(3) for b in range(3, 6)]),
              expanded, nested, (5, k4+[(0, 4)]*3)]
    counts = [0, 0, 0, 0]
    for n, edges in graphs:
        flows = valid_flows(n, edges)
        triads = []
        for bits in range(1, 1 << (n-1)):
            shore = {v for v in range(1, n) if bits >> (v-1) & 1}
            cut = cut_edges(edges, shore)
            if len(cut) == 3:
                triads.append(cut)
        queries = []
        for triad in triads:
            for subset in range(16):
                forbidden = [(triad, w) for j, w in enumerate(EVEN) if subset >> j & 1]
                queries.append((forbidden, []))
        for _ in range(130):
            constraints = []
            for triad in triads:
                for w in EVEN:
                    if rng.randrange(5) == 0:
                        constraints.extend([(triad, w)]*rng.randint(1, 2))
            pins = [(rng.randrange(len(edges)), rng.randrange(2))
                    for j in range(rng.randrange(5))]
            queries.append((constraints, pins))
        for tests, pins in queries:
            actual = solve(n, edges, tests, pins)

            def passes(mask):
                return (all((mask >> e) & 1 == val for e, val in pins) and
                        all(word(mask, triple) != forbidden for triple, forbidden in tests))

            expected = any(passes(mask) for mask in flows)
            assert expected == (actual is not None), (edges, tests, pins, actual)
            if expected:
                assert actual in flows and passes(actual)
            counts[int(expected)] += 1
            counts[2] += len(tests)
        counts[3] += len(triads)
    return counts


if __name__ == '__main__':
    rng = Random(134403)
    print('blossom comparisons:', compare_blossom(rng))
    print('flow no, yes, local exclusions, triads:', *check_flows(rng))
