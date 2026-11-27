"""Exact odd-square port tensors and two cubic polyhedral planarizations of K3,3."""

from fractions import Fraction
from itertools import combinations, product

from selecting_nonseparating_matchings import edge, matchings, neighbors


def square_words():
    """Ports are A-in, B-in, A-out, B-out, followed by their four internal edges."""
    words = []
    for word in product(range(2), repeat=8):
        outside, inside = word[:4], word[4:]
        if sum(inside) % 2 and all(outside[i]+inside[i]+inside[i-1] == 1 for i in range(4)):
            words.append(word)
    assert len(words) == 4 and all(w[0]+w[2] == w[1]+w[3] == 1 for w in words)
    return words


def weighted_control():
    words = square_words()
    count = 0
    nonfactorable = 0
    for activities in product((1, 2, 3), repeat=4):
        table = {}
        for w in words:
            first = w[0]
            second = w[1]
            table[first, second] = activities[w[4:].index(1)]
        if table[0, 0]*table[1, 1] != table[0, 1]*table[1, 0]:
            nonfactorable += 1
            continue
        for i, j in product(range(2), repeat=2):
            assert table[i, j] == table[i, 0]*Fraction(table[0, j], table[0, 0])
        count += 1
    assert count and nonfactorable
    return count, nonfactorable


def input_tracks():
    edges = list(product(range(3), range(3, 6)))
    order = [(v, w) for b in range(3) for v in (b, b+3)
             for w in ([3+(b-1)%3, b+3, 3+(b+1)%3] if v < 3 else [(b+1)%3, b, (b-1)%3])]
    positions = {e: sorted((order.index(e), order.index(e[::-1]))) for e in edges}
    # On a convex parabola two chords meet in the order given by the x-coordinate.
    # Try geometrically generic small integer perturbations; all incidence tests are exact.
    for offset in range(1, 40):
        t = [i**3 + offset*i*i + i for i in range(len(order))]
        crossings = {e: [] for e in edges}
        for e, f in combinations(edges, 2):
            a, b = positions[e]
            c, d = positions[f]
            if (a<c<b) == (a<d<b):
                continue
            ta, tb, tc, td = t[a], t[b], t[c], t[d]
            x = Fraction(ta*tb-tc*td, ta+tb-tc-td)
            key = ('cross', e, f)
            crossings[e].append((x, key))
            crossings[f].append((x, key))
        if all(len({x for x, _ in line}) == len(line) for line in crossings.values()):
            break
    else:
        raise AssertionError("Degenerate chord arrangement")
    assert all(len(line) % 2 == 0 for line in crossings.values())
    tracks = {}
    for e, (a, b) in positions.items():
        begin, end = order[a][0], order[b][0]
        steps = [('outside', a), ('inside', a)] + [k for _, k in sorted(crossings[e])]
        steps += [('inside', b), ('outside', b)]
        tracks[e] = (begin, steps, end)
    return edges, tracks, len(order)


def physical(extra):
    source, tracks, count = input_tracks()
    squares = {}
    labels = {}
    raw_edges = set()

    def site(name):
        return labels.setdefault(name, len(labels))

    def chain(key, stations, start=None, finish=None):
        ends = []
        for station in stations:
            p, q = site((station, key, 0)), site((station, key, 1))
            squares.setdefault(station, []).append((p, q))
            ends.append((p, q))
        raw_edges.update(edge(a[1], b[0]) for a, b in zip(ends, ends[1:]))
        if start is None:
            raw_edges.add(edge(ends[-1][1], ends[0][0]))
        else:
            raw_edges.add(edge(site(start), ends[0][0]))
            raw_edges.add(edge(ends[-1][1], site(finish)))

    for e, (a, stations, b) in tracks.items():
        chain(e, stations, a, b)
    for key in ('inside', 'outside'):
        anchor = ('anchor', key) if extra else None
        chain(key, [(key, i) for i in range(count)], anchor, anchor)
    if extra:
        raw_edges.add(edge(site(('anchor', 'inside')), site(('anchor', 'outside'))))
    rims = []
    for first, second in squares.values():
        rim = (first[0], second[0], first[1], second[1])
        raw_edges.update(edge(rim[i], rim[i-1]) for i in range(4))
        rims.append(rim)
    adj = neighbors(raw_edges, set(labels.values()))
    assert all(len(row) == 3 for row in adj.values())
    # Removing any one vertex leaves a biconnected graph, tested by low-link DFS.
    for skip in adj:
        when, low = {}, {}
        def dfs(v, parent):
            when[v] = low[v] = len(when)
            children = 0
            for w in adj[v] - {skip, parent}:
                if w in when:
                    low[v] = min(low[v], when[w])
                else:
                    children += 1
                    dfs(w, v)
                    assert parent is None or low[w] < when[v]
                    low[v] = min(low[v], low[w])
            assert parent is not None or children == 1
        dfs(next(v for v in adj if v != skip), None)
        assert len(when) == len(adj)-1
    # Use the physical vertex and face truth tables, then enumerate their common extensions.
    edge_ids = {e: i for i, e in enumerate(sorted(raw_edges))}
    factors = []
    covered = set()
    for rim in rims:
        outside = [next(iter(adj[v] - set(rim))) for v in rim]
        ids = [edge_ids[edge(v, u)] for v, u in zip(rim, outside)]
        ids.extend(edge_ids[edge(v, rim[(i+1)%4])] for i, v in enumerate(rim))
        factors.append((ids, square_words()))
        covered.update(rim)
    for v in adj.keys() - covered:
        ids = [edge_ids[edge(v, u)] for u in adj[v]]
        factors.append((ids, [w for w in product(range(2), repeat=3) if sum(w) == 1]))
    # Table extension checks all sites independently and propagates any fixed column.
    def extend(word):
        while True:
            prior = len(word)
            candidates = []
            for ids, table in factors:
                allowed = [w for w in table if all(word.get(i, b) == b for i, b in zip(ids, w))]
                if not allowed:
                    return
                for pos, i in enumerate(ids):
                    if all(w[pos] == allowed[0][pos] for w in allowed):
                        word[i] = allowed[0][pos]
                if len(allowed) > 1:
                    candidates.append((len(allowed), ids, allowed))
            if len(word) == prior:
                break
        if not candidates:
            assert len(word) == len(raw_edges)
            yield word
            return
        _, ids, choices = min(candidates, key=lambda c: c[0])
        for w in choices:
            yield from extend(word | dict(zip(ids, w)))
    counts = {}
    rep = {e: edge_ids[edge(site(a), site((stations[0], e, 0)))]
           for e, (a, stations, _) in tracks.items()}
    for w in extend({}):
        projected = frozenset(e for e, i in rep.items() if w[i])
        counts[projected] = counts.get(projected, 0) + 1
    direct = set(matchings(neighbors(source, range(6)), set(range(6))))
    assert counts == {m: (1 if extra else 4) for m in direct}
    return len(adj), len(rims), sum(counts.values()), len(direct)


if __name__ == "__main__":
    print("factorable and nonfactorable local activity tables", *weighted_control())
    for extra in (False, True):
        print("extra rung, physical sites, odd squares, compatible matchings, projections",
              extra, *physical(extra))
