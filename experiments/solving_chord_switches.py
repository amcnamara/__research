"""Exact chord activations, two-page widths, and a same-crossings marked decision pair."""

from collections import Counter
from functools import lru_cache
from itertools import combinations

from grouped_tree_selection import rank
from selecting_nonseparating_matchings import TUTTE, components, edge, matchings, neighbors
from spanning_tree_clause_selection import minor


def endpoints(word):
    ends = {}
    for i, x in enumerate(word):
        ends.setdefault(x, []).append(i)
    assert all(len(pair) == 2 for pair in ends.values())
    return ends


def crossing_graph(word):
    ends = endpoints(word)
    adj = {x: set() for x in ends}
    for a, b in combinations(ends, 2):
        i, j = ends[a]
        p, q = ends[b]
        if (i < p < j) != (i < q < j):
            adj[a].add(b)
            adj[b].add(a)
    return adj


def colors(adj):
    labels = {}
    for x in adj:
        if x in labels:
            continue
        labels[x] = 0
        queue = [x]
        for u in queue:
            for v in adj[u]:
                if v not in labels:
                    labels[v] = 1 - labels[u]
                    queue.append(v)
                assert labels[u] != labels[v]
    return labels


def raw_support(word):
    sites = set(range(len(word)))
    rim = {edge(i, (i + 1) % len(word)) for i in sites}
    chords = {x: tuple(e) for x, e in endpoints(word).items()}
    all_edges = rim | set(chords.values())
    assert len(all_edges) == 3 * len(word) // 2
    adj = neighbors(all_edges, sites)
    counts = Counter()
    for m in matchings(adj, sites):
        if components(all_edges - m, sites) == 1:
            counts[sum(1 << x for x, e in chords.items() if e not in m)] += 1
    return counts


def activation_support(word):
    n = len(word)
    size = len(endpoints(word))
    counts = Counter({0: 1})
    for mask in range(1, 1 << size):
        active = [i for i, x in enumerate(word) if mask >> x & 1]
        used = [x for x in range(size) if mask >> x & 1]
        number = {x: j for j, x in enumerate(used)}
        k = len(used)
        assert len(active) == 2 * k
        for offset in (0, 1):
            kept = Counter()
            for j, p in enumerate(active):
                q = active[(j + 1) % len(active)]
                if j % 2 == offset:
                    if (q - p) % n != 1:
                        break
                else:
                    kept[edge(number[word[p]], number[word[q]])] += 1
            else:
                trees = minor(k, kept, (0,))
                assert trees in (0, k)
                counts[mask] += trees // k
    return +counts


def page_graph(word, inside):
    """Disk regions encoded by the inside chords separating them from the root region."""
    current = 0
    before_after = {}
    outside = {}
    for x in word:
        if x in inside:
            following = current ^ (1 << x)
            pair = edge(current, following)
            assert before_after.setdefault(x, pair) == pair
            current = following
        else:
            outside.setdefault(x, []).append(current)
    assert current == 0
    return {**before_after, **{x: tuple(p) for x, p in outside.items()}}


def exact_width(size, cut):
    @lru_cache(None)
    def visit(mask):
        if mask & (mask - 1) == 0:
            return cut[mask]
        first = mask & -mask
        part = (mask - 1) & mask
        best = size * 5
        while part:
            if part & first:
                best = min(best, max(visit(part), visit(mask ^ part)))
            part = (part - 1) & mask
        return max(cut[mask], best)
    return visit((1 << size) - 1)


def width_control(word):
    adj = crossing_graph(word)
    side = colors(adj)
    inside = {x for x in side if side[x] == 0}
    region_edges = page_graph(word, inside)
    regions = sorted({r for e in region_edges.values() for r in e})
    cols = [(1 << regions.index(a)) ^ (1 << regions.index(b))
            for a, b in (region_edges[x] for x in range(len(adj)))]
    n = len(adj)
    total_rank = rank(cols)
    assert total_rank == len(inside)
    rho, carving = {}, {}
    rim = list(zip(word, word[1:] + word[:1]))
    for mask in range(1 << n):
        selected = [i for i in range(n) if mask >> i & 1]
        other = [i for i in range(n) if i not in selected]
        rho[mask] = rank(sum(1 << j for j in other if j in adj[i]) for i in selected)
        assert rho[mask] == rank(cols[i] for i in selected) + rank(cols[i] for i in other) - total_rank
        carving[mask] = sum(((mask >> a) ^ (mask >> b)) & 1 for a, b in rim)
    rw, cw = exact_width(n, rho), exact_width(n, carving)
    assert cw == 2 * (rw + 1)
    return rw, cw


def forced_interval():
    fragment = {1, 4, 5, 6, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33}
    internal = [e for e in TUTTE if fragment.issuperset(e)]
    adj = neighbors(internal, fragment)
    def paths(start, finish):
        def visit(v, left, route):
            if v == finish:
                if not left:
                    yield route
                return
            for w in sorted(adj[v] & left):
                yield from visit(w, left - {w}, route + [w])
        return list(visit(start, fragment - {start}, [start]))
    assert [len(paths(a, b)) for a, b in ((1, 6), (1, 23), (6, 23))] == [4, 2, 0]
    q = 100
    pole_edges = set(internal) | {(a + 46, b + 46) for a, b in internal}
    pole_edges.update([edge(6, q), edge(52, q), edge(23, 69)])
    line = paths(1, 6)[0]
    whole = line + [q] + [v + 46 for v in reversed(line)]
    chords = sorted(pole_edges - {edge(a, b) for a, b in zip(whole, whole[1:])})
    labels = {v: 6 + i for i, e in enumerate(chords) for v in e}
    assert len(chords) == 15 and q not in labels
    return [1 if v == q else labels[v] for v in whole]


def check_native(word):
    n = len(word)
    es = set(map(tuple, endpoints(word).values())) | {edge(i, (i + 1) % n) for i in range(n)}
    sites = set(range(n))
    assert len(es) == 3 * n // 2
    colors(crossing_graph(word))
    for a, b in combinations(sites, 2):
        rest = sites - {a, b}
        assert components([e for e in es if rest.issuperset(e)], rest) == 1


def main():
    w = [0, 1, 3, 2, 5, 1, 0, 4, 5, 2, 3, 4]
    v = [1, 0, 3, 2, 5, 0, 1, 4, 5, 2, 3, 4]
    assert crossing_graph(w) == crossing_graph(v)
    expected = ([0, 15, 29, 39, 53, 63, 63], [0, 15, 30, 39, 54, 63, 63])
    interval = forced_interval()
    grown = []
    for base, masks in zip((w, v), expected):
        assert raw_support(base) == activation_support(base) == Counter(masks)
        where = base.index(1)
        grown.append(base[:where] + interval + base[where + 1:])
    assert crossing_graph(grown[0]) == crossing_graph(grown[1])
    checked = []
    for word in grown:
        check_native(word)
        c = raw_support(word)
        checked.append((sum(c.values()), sum(m for mask, m in c.items() if mask & 1)))
    assert checked == [(48, 32), (16, 0)]
    print(f"Same labeled crossings on 42 vertices: (all cycles, using chord 0) = {checked}.")

    for a, b in ((2, 3), (3, 3), (4, 4)):
        x, y = list(range(a)), list(range(a, a + b))
        word = x + y + x[::-1] + y[::-1]
        check_native(word)
        assert width_control(word) == (1, 4)
        assert raw_support(word) == activation_support(word)
    print("Complete bipartite crossing controls: all cut ranks, rank-width 1, carving width 4.")
    print(f"Six-chord base widths (rank, carving): {width_control(w)}.")


if __name__ == '__main__':
    main()
