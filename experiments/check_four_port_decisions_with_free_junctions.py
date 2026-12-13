"""Compare four-cut substitutions with incidence and join constraints."""
from collections import Counter
from itertools import permutations, product, combinations
import networkx as nx
from four_edge_cuts_at_the_coupled_coloring_marker import caps, change_type, kernel_flow, solve
from lifting_two_disjoint_joins_through_four_port_replacements import eight_flow


def tables(edges, ports):
    names = {v: i for i, v in enumerate(dict.fromkeys([x for e in edges for x in e] + list(ports)))}

    def col(v):
        return 1 << names[v]
    basis = {}

    def reduce(b, m):
        while b and b.bit_length() in basis:
            c, t = basis[b.bit_length()]
            b ^= c
            m ^= t
        return b, m
    cycles = [0]
    for i, (x, y) in enumerate(edges):
        b, m = reduce(col(x) ^ col(y), 1 << i)
        if b:
            basis[b.bit_length()] = b, m
        else:
            cycles.extend([z ^ m for z in cycles])
    masks = {}
    for w in product((0, 1), repeat=len(ports)):
        p = 0
        for v, k in zip(ports, w):
            if k:
                p ^= col(v)
        b, t = reduce(p, 0)
        masks[w] = [] if b else [z ^ t for z in cycles]
    full = (1 << len(edges)) - 1
    counts = Counter()
    for word in product((1, 2, 3), repeat=len(ports)):
        a, b = (masks[tuple((z >> i) & 1 for z in word)] for i in (0, 1))
        ways = sum(x | y == full for x in a for y in b)
        if ways:
            counts[word] = ways
    return counts


def models():
    h = nx.Graph()
    for i in range(9):
        h.add_edges_from(((i, (i + 1) % 9), (9 + i, 9 + (i + 4) % 9), (i, 9 + i)))
    h.remove_edges_from([(1, 2), (9, 13)])
    yield h, (9, 13, 1, 2)
    i = nx.petersen_graph()
    i.remove_nodes_from([0, 1])
    yield i, (4, 5, 2, 6)
    x = nx.petersen_graph()
    x.remove_edges_from([(0, 1), (3, 8)])
    yield x, (0, 1, 3, 8)
    yield nx.path_graph(2), (0, 0, 1, 1)


def support_test(g, p):
    z = tables(list(g.edges), p)
    answers = caps(g, p)
    for (i, s), v in answers.items():
        assert (v is not None) == any((x[0] == x[i]) == s for x in z)
        if v is not None:
            assert v[0] in z
    result = tuple(z[w] for w in [(1, 1, 1, 1), (1, 1, 2, 2), (1, 2, 1, 2), (1, 2, 2, 1)])
    return z, result


def restore(index, g, ports, wires, colors):
    target = tuple(colors[j] for j in range(4))
    inside, given = next((w[1], w[0]) for w in caps(g, ports).values() if w and any(
        tuple(order[c - 1] for c in w[0]) == target for order in permutations((1, 2, 3))))
    colorset = next(order for order in permutations((1, 2, 3))
                    if tuple(order[c - 1] for c in given) == target)
    for k, v in enumerate(ports):
        wires[k][index] = (index, v)
    for e, c in inside.items():
        key = (index,) + e
        wires[key] = [(index, u) for u in e]
        colors[key] = colorset[c - 1]


def conserved(wires, colors):
    balance = Counter()
    for e, (x, y) in wires.items():
        assert colors[e] in (1, 2, 3)
        balance[x] ^= colors[e]
        balance[y] ^= colors[e]
    assert not any(balance.values())


def revisit():
    h, p = next(models())
    r, t = nx.cycle_graph(4), (0, 2, 1, 3)
    table1, _ = support_test(h, p)
    table2, pat = support_test(r, t)
    assert pat == (2, 0, 1, 1)
    wires = {i: [0, 1] for i in range(4)}
    colors = dict.fromkeys(wires, 1)
    change_type(wires, colors, 0, tuple(range(4)))
    target = tuple(colors[j] for j in range(4))
    assert target in table1 and target not in table2
    restore(0, h, p, wires, colors)
    conserved(wires, colors)
    prev = colors.copy()
    change_type(wires, colors, 1, tuple(range(4)))
    changed = sum(c != colors[e] for e, c in prev.items() if e not in range(4))
    assert changed > 0
    conserved(wires, colors)
    end = tuple(colors[j] for j in range(4))
    assert end in table1 and end in table2
    restore(1, r, t, wires, colors)
    conserved(wires, colors)
    print("retouched", target, end, changed, sum(v * table2[w] for w, v in table1.items()))


def expanded():
    # One free H and four X poles, on the complete graph of size five.
    graph = nx.Graph()
    port = {}
    for i in range(5):
        g, p = list(models())[2 if i else 0]
        ids = {x: len(graph) + j for j, x in enumerate(g)}
        graph.update(nx.relabel_nodes(g, ids))
        for v, x in zip(sorted(set(range(5)) - {i}), p):
            port[i, v] = ids[x]
    graph.add_edges_from((port[i, j], port[j, i]) for i, j in combinations(range(5), 2))
    return graph


def pairs_and_exteriors():
    controls = list(models()) + [(nx.cycle_graph(4), (0, 2, 1, 3))]
    g = nx.complete_graph(4)
    g.remove_edge(0, 1)
    g.add_edges_from([(0, 4), (1, 4), (4, 5), (5, 6), (6, 7)])
    controls.append((g, (5, 6, 7, 7)))
    real = []
    substitute = []
    free = tables([], (0,) * 4)
    bridge = tables([(0, 1), (0, 1)], (0, 0, 1, 1))
    assert len(free) == len(bridge) == 21
    reps = [(1, 1, 1, 1), (1, 1, 2, 2), (1, 2, 1, 2), (1, 2, 2, 1)]
    assert tuple(bridge[u] for u in reps) == (3, 3, 2, 2)
    for (g, p), expected in zip(controls, [
            (0, 1, 5, 6), (2, 2, 0, 0), (0, 0, 2, 2), (0, 0, 1, 1), (2, 0, 1, 1), (0, 0, 0, 0)], strict=True):
        tab, pattern = support_test(g, p)
        assert pattern == expected
        failed = [k for k, w in caps(g, p).items() if w is None]
        if not failed:
            new = free
        elif len(failed) == 6:
            new = {}
        else:
            (i, same), = failed
            new = {word: 1 for word in free if (word[0] == word[i]) != same}
            assert new.keys() == tab.keys()
        real.append(tab)
        substitute.append(new)
    real.extend([free, bridge])
    substitute.extend([free, bridge])
    joins = Counter()
    for perm in permutations(range(4)):
        def combine(a, b):
            return sum(m * b.get(tuple(word[k] for k in perm), 0) for word, m in a.items())
        for i, j in product(range(len(real)), repeat=2):
            old = combine(real[i], real[j])
            for a, b in [(real, substitute), (substitute, real), (substitute, substitute)]:
                assert bool(old) == bool(combine(a[i], b[j]))
            joins[i, j, perm] = old
    assert joins[1, 2, (0, 1, 2, 3)] == 0 and joins[1, 2, (0, 2, 1, 3)] == 24
    assert (len(joins), sum(x > 0 for x in joins.values())) == (1536, 1144)
    print('caps, ordered tests, positive', 6 * len(controls),
          len(joins), sum(x > 0 for x in joins.values()))

    # The second free junction has two parallel cables to the first.
    wires = {i: [0, 1 + i // 2] for i in range(4)}
    wires.update({4: [1, 2], 5: [1, 2]})
    cases = 0
    for w in bridge:
        for x, y in product((1, 2, 3), repeat=2):
            if w[0] ^ w[1] ^ x ^ y or w[2] ^ w[3] ^ x ^ y:
                continue
            colors = dict(enumerate(w + (x, y)))
            conserved(wires, colors)
            change_type(wires, colors, 0, range(4))
            conserved(wires, colors)
            assert [colors[0] == colors[j] for j in range(4)] != [w[0] == c for c in w]
            cases += 1
    assert cases == sum(bridge.values())
    print('changes through the two free junctions', cases)


def joins(pairs):
    # Direct parity on every edge partition. Retain every identity and both ends of loops.
    n = max([v for e in pairs for v in e], default=0) + 1
    target = sum((sum((u == v) + (w == v) for u, w in pairs) % 2) << v for v in range(n))
    parities = [0]
    for x, y in pairs:
        parities.extend([m ^ (1 << x) ^ (1 << y) for m in parities])
    valid = [s for s, t in enumerate(parities) if t == target]
    return [(s, t) for s in valid for t in valid if not s & t]


def linkage():
    cases = Counter()
    for g in nx.graph_atlas_g():
        if not g or min(dict(g.degree()).values()) < 2 or max(dict(g.degree()).values()) > 4:
            continue
        pairs = list(g.edges)
        j = joins(pairs)
        assert len(j) == tables(pairs, ())[()]
        wires = dict(enumerate(pairs))
        assignment = eight_flow(wires)
        assert bool(j) == (assignment is not None)
        if j:
            conserved(wires, assignment)
        cases[sum(d % 2 for _, d in g.degree()), bool(j)] += 1
    print('atlas', cases)
    assert sum(cases.values()) == 220
    # Test a positive eight-vertex cubic core. The Petersen example
    # admits a T-join (for instance its spokes) but no disjoint pair.
    for g in [nx.cubical_graph(), nx.petersen_graph()]:
        pairs = list(g.edges)
        j = joins(pairs)
        assert bool(j) == (len(g) == 8)
        if j:
            assert eight_flow(dict(enumerate(pairs))) is not None
        else:
            assert all(g.has_edge(v, v+5) for v in range(5))
            try:
                eight_flow(dict(enumerate(pairs)))
            except ValueError:
                pass
            else:
                raise AssertionError('must not infer NO from a large odd set')
    k = list(nx.complete_graph(4).edges)
    j = joins(k)
    assert len(j) == 6 and all(x.bit_count() == y.bit_count() == 2 and x != y for x, y in j)
    # Non-trail path in the line graph of a four-spoke wheel after adding terminal leaves.
    # The 03 detour is dropped. The other three paths keep their edge identities.
    paths = [[(1, 0), (0, 3), (0, 2)], [(3, 4)], [(1, 4)], [(2, 3)]]
    used = set()
    for row, (s, t) in zip(paths, [(1, 2), (3, 4), (1, 4), (2, 3)], strict=True):
        assert all(set(x) & set(y) for x, y in zip(row, row[1:]))
        assert all(nx.wheel_graph(5).has_edge(*e) for e in row)
        keys = {tuple(sorted(e)) for e in row}
        assert used.isdisjoint(keys)
        used.update(keys)
        assert nx.has_path(nx.Graph(row), s, t)
    for pairs in [[(0, 0)], [(0, 1)] * 3, [(0, 1)] * 2 + [(0, 0)],
                  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 1), (0, 2), (0, 2)]]:
        if max(dict(nx.MultiGraph(pairs).degree()).values()) <= 4:
            baseline = kernel_flow(dict(enumerate(pairs)))
            assert bool(joins(pairs)) == (baseline is not None)
            if baseline:
                conserved(dict(enumerate(pairs)), baseline)
        ans = eight_flow(dict(enumerate(pairs)))
        assert bool(joins(pairs)) == (ans is not None)
        if ans:
            conserved(dict(enumerate(pairs)), ans)


def lifted():
    graph = expanded()
    try:
        solve(graph)
    except ValueError as ex:
        assert 'more than two' in str(ex)
    else:
        raise AssertionError("expected the two-odd-site refusal")
    stats = {}
    ans = solve(graph, stats=stats, kernel=eight_flow)
    assert ans is not None and len(ans) == 87
    assert all({ans[min(x, y), max(x, y)] for y in graph[x]} == {1, 2, 3} for x in graph)
    print('reconstructed original edges', len(graph), len(ans), stats)


if __name__ == "__main__":
    pairs_and_exteriors()
    revisit()
    linkage()
    lifted()
