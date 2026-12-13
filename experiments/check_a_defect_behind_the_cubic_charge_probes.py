"""Literal three-position probe and all owner functions on the growing example."""

from collections import Counter
from itertools import combinations, product

from moving_a_ternary_charge_past_a_prescribed_cubic_probe import (
    ChargeTorus, direction, holds, solve,
)


def move(p, frozen, colors, old, new):
    """A translation by a path moving the remaining negative demand."""
    assert old not in frozen and new not in frozen
    queue = [old]
    parent = {old: None}
    for v in queue:
        if v == new:
            break
        for u in p.adj[v].values():
            if u not in frozen and u not in parent:
                parent[u] = v
                queue.append(u)
    assert new in parent
    out = colors.copy()
    while new != old:
        u = parent[new]
        e = tuple(sorted((u, new), key=p.col))
        out[e] = (out[e]+direction(u, e)) % 3
        new = u
    return out


def check_gate_word(p, colors, sink):
    a = p.assignment(colors, 1)
    failures = [v for v, c in zip(p.where, p.rows) if not holds(c, a)]
    assert failures == [sink]
    return a


def test_queries(n, sign):
    p = ChargeTorus(n, sign, 32)
    u, v = p.u, p.v
    left, right = p.tags(u), p.tags(v)
    ext = [(p.adj[w][i], w) for w in [u, v] for i in [0, 1]]
    e = p.shift_edge
    sink = (n//2, n//2, 0)
    demand = {e[0]: 1, sink: -1}
    assert solve(p.adj, p.edges, {e[0]: 1}, {}) == (None, None)
    tally = Counter()
    checks = 0
    for (ab, i), (cd, j) in product(left.items(), right.items()):
        t = (ab[1]+cd[1]) % 3
        results = []
        for x in (t, (t+1) % 3, (t+2) % 3):
            pins = dict(zip(ext+[e], ab+cd+(x,)))
            k, word = solve(p.adj, p.edges, demand, pins)
            results.append(k)
            if k is None:
                continue
            pins[u, v] = sum(ab) % 3
            assert solve(p.adj, p.edges, demand, pins)[0] == k
            # Actual third label in the variable block, including a zero.
            scalar = 2*p.real[e][t]-2+int(x == t)
            a = check_gate_word(p, word, sink)
            assert all(p.names[r].items() <= a.items() for r in (i, j, scalar))
            # Expose three additional owners. Query the current defect each
            # time, so leaving that chosen completion in place would fail.
            frozen = {u, v, e[0]}
            old = sink
            for step in range(3):
                new = (n//2+1+step, n//2+1+step, 0)
                nxt = move(p, frozen, word, old, new)
                assert all(nxt[f] == word[f] for y in frozen for f in p.ports[y])
                b = check_gate_word(p, nxt, new)
                assert all(p.names[r].items() <= b.items() for r in (i, j, scalar))
                oldpins = {f: word[f] for y in frozen for f in p.ports[y]}
                dim, _ = solve(p.adj, p.edges, {e[0]: 1, old: -1}, oldpins)
                assert dim is not None
                assert dim == solve(p.adj, p.edges, {e[0]: 1, new: -1}, oldpins)[0]
                frozen.add(old)
                word, old = nxt, new
                checks += 1
        tally[tuple(results)] += 1
    dim = n*n-3
    assert tally == Counter({(None,)*3: 54, (dim,)*3: 27})
    assert checks == 243
    print("n, sign, variables, clauses, labels, probes, moves", n, sign,
          p.n, len(p.rows), len(p.names), tally, checks)
    return p


def check_pairs(p):
    # Connectivity after removal of any two vertices verifies that all
    # mutually consistent pairs of local states extend off a distant sink.
    vertices = set(p.adj)
    for u, v in combinations(vertices, 2):
        rest = vertices-{u, v}
        queue = [rest.pop()]
        for t in queue:
            for w in p.adj[t].values():
                if w in rest:
                    queue.append(w)
                    rest.remove(w)
        assert not rest
    owners = [w for w in p.owner[1:] for _ in range(2)] + [w for w in p.where for _ in range(7)]
    tables = {}
    types = set()
    by_owner = {}
    for w in vertices:
        readings = [a for a in product(range(3), repeat=3)
                    if sum(direction(w, e)*v for e, v in zip(p.ports[w], a)) % 3
                    == int(w == p.shift_edge[0])]
        assert len(readings) == 9
        tables[w] = [p.assignment(dict(zip(p.ports[w], a)), 1) for a in readings]
        by_owner[w] = readings
    for w, label in zip(owners, p.names, strict=True):
        assert label.keys() <= tables[w][0].keys()
        row = tuple(int(label.items() <= d.items()) for d in tables[w])
        types.add((tuple(by_owner[w]), row))

    # Scale each conditional mean and residual by nine. For each pair of
    # functions at one vertex check the decomposition. On distinct owners
    # one shared edge is the only possible overlap.
    components = {}
    for readings, row in types:
        mean = sum(row)
        h = {(j, c): 3*sum(b for a, b in zip(readings, row) if a[j] == c)-mean
             for j, c in product(range(3), repeat=2)}
        rem = [9*b-mean-sum(h[j, x] for j, x in enumerate(a))
               for a, b in zip(readings, row)]
        components[readings, row] = mean, h, rem
    for (r, f), (s, g) in product(types, repeat=2):
        a, h, x = components[r, f]
        b, k, y = components[s, g]
        if r == s:
            assert 81*sum(i*j for i, j in zip(f, g)) == (
                9*a*b+3*sum(h[t]*k[t] for t in h)+sum(i*j for i, j in zip(x, y)))
        for l, m in product(range(3), repeat=2):
            num = sum(i*j for u, i in zip(r, f) for v, j in zip(s, g) if u[l] == v[m])
            assert 27*num == 9*a*b+3*sum(h[l, c]*k[m, c] for c in range(3))
    print("vertices, pairs, function types, ordered label pairs", len(vertices),
          len(vertices)*(len(vertices)-1)//2, len(types), len(owners)**2)


if __name__ == '__main__':
    for forced in (0, 1):
        check_pairs(test_queries(10, forced))
