"""Rebuild the matching transfer from integral local certificates.

The producer can optionally be used as a test target with --compare. No
producer routines are needed to build the graph, choose an assignment,
or verify a proof row. Variables here are zero on selected source edges.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from random import Random
import sys


ONE = {(): 1}
ZERO = {}


def add(*terms):
    out = Counter()
    for p in terms:
        out.update(p)
    return {k: v for k, v in out.items() if v}


def scale(c, p):
    return {k: v*c for k, v in p.items() if v*c}


def inv(p):
    return add(ONE, scale(-1, p))


def mul(*terms):
    out = ONE
    for p in terms:
        out = add(*({tuple(sorted(m+n)): a*b} for m, a in out.items()
                    for n, b in p.items()))
    return out


def var(i):
    return {(i,): 1}


def evaluate(p, selected):
    return sum(c for m, c in p.items() if selected.isdisjoint(m))


def violation(row, pattern):
    return mul(*(r if bit else inv(r) for r, bit in zip(row, pattern, strict=True)))


def source_row(key):
    kind, sites = key
    if kind == "pigeon":
        return {tuple(sorted(sites)): 1}
    if kind == "boolean":
        i, = sites
        return {(i, i): 1, (i,): -1}
    assert kind == "pair" and len(sites) == 2 and sites[0] != sites[1]
    return mul(*(inv(var(i)) for i in sites))


def certificate(p, sites, pigeon, trace):
    """Return a checked sum of monomial multiples in the literal convention.

    The actual PC proof can multiply one variable at a time, then add.
    No cancellation at degree four is permitted.
    """
    assert all(len(m) <= 3 and set(m) <= set(sites) for m in p)
    steps = []
    r = p

    def subtract(c, key, factors):
        nonlocal r
        if c:
            steps.append((c, key, factors))
            r = add(r, mul({factors: -c}, source_row(key)))

    if pigeon:
        subtract(evaluate(p, set()), ("pigeon", sites), ())
    while r:
        m = max(r, key=lambda k: (len(k), k))
        if len(m) < 2:
            raise ValueError(("unpaid affine part", r))
        i, j = m[:2]
        key = ("boolean", (i,)) if i == j else ("pair", (i, j))
        subtract(r[m], key, m[2:])

    actual = ZERO
    for c, key, factors in steps:
        q = source_row(key)
        assert key[0] != "pigeon" or (pigeon and key[1] == sites)
        assert set(key[1]) <= set(sites)
        for i in factors:
            q = mul(q, var(i))
        height = max(map(len, q))
        assert height <= 3
        trace["cap"] = max(height, trace["cap"])
        trace["multiples"] += 1
        actual = add(actual, scale(c, q))
    assert p == actual
    trace["forms"] += 1
    return steps


def verify_star(row, sites, pigeon, trace):
    """Verify the full equation and the usual separate literal versions."""
    assert len(row) == 3
    bad = [violation(row, bits) for bits in product((0, 1), repeat=3) if sum(bits) != 1]
    good = [violation(row, bits) for bits in product((0, 1), repeat=3) if sum(bits) == 1]
    assert add(*bad) == inv(add(*good))
    for p in bad + [add(*bad)] + [mul(a, b) for a, b in combinations(row, 2)]:
        certificate(p, sites, pigeon, trace)
    for a in row:
        b = inv(a)
        for f in (a, b):
            certificate(add(mul(f, f), scale(-1, f)), sites, pigeon, trace)
        certificate(add(a, b, scale(-1, ONE)), sites, pigeon, trace)


def interpolate(ports, hole, taken):
    """Route a singleton external choice or, at a hole, the empty load."""
    bias = int(hole and None in taken)
    return add(scale(bias, ONE), *(scale(int(i in taken)-bias, inv(var(i)))
                                    for i in ports if i is not None))


def key(a, b):
    assert a != b
    return (min(a, b), max(a, b))


def components(adj, omitted=()):
    alive = set(range(len(adj))) - set(omitted)
    while alive:
        start = min(alive)
        seen = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            fresh = (adj[u] & alive) - seen
            seen.update(fresh)
            stack.extend(fresh)
        yield sorted(seen)
        alive.difference_update(seen)

def rebuild(h, n, edges, selected):
    """Reconstruct from half-edges, selecting one lifted near-perfect matching."""
    m = len(edges)
    neighbors = [{} for _ in range(2*(h+n))]
    for offset in (0, h+n):
        for i, (p, q) in enumerate(edges):
            u, v = offset+p, offset+h+q
            assert 0 <= p < h and 0 <= q < n and u not in neighbors[v]
            neighbors[u][v] = neighbors[v][u] = i
    for v in range(h, h+n):
        neighbors[v][v+n+h] = neighbors[v+n+h][v] = None
    addr, labels, matching, adj, barrier = {}, {}, set(), [], set()
    provenance = []
    missing = 0

    def site(origin=((), False), blocked=False):
        if blocked:
            barrier.add(len(adj))
        adj.append(set())
        provenance.append(origin)
        return len(adj)-1

    def edge(u, v, poly, take=False):
        assert key(u, v) not in labels
        assert max(map(len, poly), default=0) <= 1
        adj[u].add(v)
        adj[v].add(u)
        labels[key(u, v)] = poly
        if take:
            matching.add(key(u, v))

    for u, ports in enumerate(neighbors):
        order = sorted(ports)
        pigeon = u % (n+h) < h
        wires = [ports[v] for v in order]
        sites = tuple(i for i in wires if i is not None)
        assert 1 <= len(sites) <= 3
        active = [j for j, i in enumerate(wires) if i in selected]
        assert len(active) <= 1 and (active or pigeon)
        gap = 2*active[0] if active else 0
        missing += int(not active)
        path = [site((sites, pigeon), (i % 2 == int(pigeon)))
                for i in range(2*len(order)-1)]
        for j, v in enumerate(order):
            uport = path[2*j]
            f = interpolate(wires, not pigeon, [ports[v]])
            if v > u:
                addr[u, v] = uport, f
            else:
                previous, g = addr[v, u]
                assert g == f
                edge(previous, uport, g, ports[v] in selected)
        # An internal edge is used exactly when the chosen external port
        # leaves this edge in the unique matching of the two even subpaths.
        for i, (x, y) in enumerate(zip(path, path[1:])):
            used = [value for j, value in enumerate(wires)
                    if (i < 2*j) == (i % 2 == 0)]
            edge(x, y, interpolate(wires, not pigeon, used),
                 (i < gap) == (i % 2 == 0))

    assert missing == 2*(h-n)
    groups = list(components(adj))
    assert all(len(c) % 2 == 0 for c in groups)
    free = [[v for v in c for _ in range(3-len(adj[v]))] for c in groups]
    assert all(len(g) >= 2 and len(g) % 2 == 0 for g in free)
    if h == n+1:
        assert (len(adj), len(labels), sum(map(len, free))) == (8*m-2, 10*m-3*n-4, 4*m+6*n+2)
    joins = [(g[0], free[j-1][1]) for j, g in enumerate(free)]
    for g in free:
        joins.extend(zip(g[2::2], g[3::2], strict=True))
    for endpoints in joins:
        latches = (site(blocked=True), site(blocked=True))
        edge(*latches, ZERO)
        for v, w in zip(endpoints, latches, strict=True):
            root, a, b, c, d = [site() for _ in range(5)]
            edge(v, w, ZERO)
            for x, y in ((w, root), (a, c), (b, d)):
                edge(x, y, ONE, True)
            for x, y in ((root, a), (root, b), (a, d), (b, c), (c, d)):
                edge(x, y, ZERO)
    assert len(list(components(adj))) == 1
    assert all(len(s) == 3 for s in adj)
    if h == n+1:
        assert (len(adj), len(labels)) == (32*m+36*n+10, 48*m+54*n+15)
    rest = list(components(adj, barrier))
    assert all(len(s) in (1, 5) for s in rest)
    assert len(rest)-len(barrier) == missing
    assert len(set(v for e in matching for v in e)) == 2*len(matching) == len(adj)-missing
    trace = Counter()
    for v, (sites, pigeon) in enumerate(provenance):
        verify_star([labels[key(v, w)] for w in sorted(adj[v])], sites, pigeon, trace)
    if not missing:
        assert {e for e, f in labels.items() if evaluate(f, selected)} == matching
    return labels, (len(adj), len(matching), len(barrier), len(rest), len(groups),
                    sum(u == v for u, v in joins)), trace


def compare_producer(h, n, edges, labels):
    from cubic_regular_matching_from_the_twin_hole_loads import cubic, path_split, twin
    graph = cubic(path_split(twin(h, n, edges)))
    assert set(labels) == {key(a, b) for a, b in graph.edges}
    for (u, v), poly in labels.items():
        # Convert unselected variables to selected bits before comparing.
        mask = sum(poly.values()) % 2
        for m, coefficient in poly.items():
            if m and coefficient % 2:
                mask |= 2 << m[0]
        assert graph[u][v]["mask"] == mask
    return len(labels)

def expansion_checks():
    from itertools import permutations
    # Normalize the first permutation to the identity by relabelling rows.
    # Exhaust the second and third, recording every failing-set containment.
    checked, failures, singleton = 0, 0, 0
    for h in range(2, 6):
        n = h-1
        subsets = [s for t in range(1, n+1) if 7*t//4 <= n
                   for s in combinations(range(h), t)]
        for p, q in product(permutations(range(h)), repeat=2):
            neighborhoods = [sum(1<<v for v in {i, p[i], q[i]} if v<n) for i in range(h)]
            for subset in subsets:
                once = seen = 0
                for i in subset:
                    mask = neighborhoods[i]
                    once = (once & ~mask) | (mask & ~seen)
                    seen |= mask
                checked += 1
                if 2*once.bit_count() < len(subset):
                    failures += 1
                    singleton += int(len(subset) == 1)
                    assert seen.bit_count() <= 7*len(subset)//4
    assert (checked, failures, singleton) == (221876, 6761, 617)
    print("failure containment checks, hits, singleton hits", checked, failures, singleton)


def local():
    totals = Counter()
    for d in (1, 2, 3):
        sites = tuple(range(d))
        for pigeon in (False, True):
            ports = sites if pigeon else sites+(None,)
            for bins in product(range(3), repeat=len(ports)):
                row = [interpolate(ports, not pigeon,
                                   [p for p, j in zip(ports, bins) if j == r])
                       for r in range(3)]
                verify_star(row, sites, pigeon, totals)
                totals["stars"] += 1
    print("all ordered partitions", totals)
    # Wrong sign at a degree-three hole. Every legal source load refutes it.
    x = tuple(inv(var(i)) for i in range(3))
    for selected in (set(), {0}, {1}, {2}):
        count = sum(evaluate(a, selected) for a in (*x, add(*x))) % 2
        assert count == 0
    # Over the integers the degree-three indicator rejects 111.
    assert evaluate(inv(add(*(violation(x, bits) for bits in product((0, 1), repeat=3)
                              if sum(bits) == 1))), set()) == 1
    assert (1+3) % 2 == 0
    try:
        verify_star([x[0], x[1], add(*x, x[2])], (0, 1, 2), False, totals)
    except ValueError:
        pass
    else:
        raise AssertionError("a missing constant made it through the certificate test")


def sample(h, n, seed):
    rng = Random(seed)
    matchings = [set((i, v) for i, v in enumerate(rng.sample(range(h), h)) if v < n)
                 for _ in range(3)]
    return sorted(set.union(*matchings)), matchings[0]


def controls():
    for h, n, edges in ((2, 1, [(0, 0), (1, 0)]),
                        (3, 2, [(0, 0), (1, 0), (2, 1)])):
        yield h, n, edges, {x for x in edges if x[0] != 1}
    for n in (3, 7, 11):
        yield n+1, n, *sample(n+1, n, 17)
    for n in (2, 3):
        pairs = [(i, j) for i in range(n) for j in range(n) if n == 3 or i == j]
        yield n, n, pairs, {(i, i) for i in range(n)}


def check(compare=False):
    total = Counter()
    for h, n, edges, chosen in controls():
        selected = {edges.index(e) for e in chosen}
        labels, stats, trace = rebuild(h, n, edges, selected)
        assert trace["forms"] == 18*stats[0] and trace["cap"] <= 3
        fingerprint = sha256(repr([(e, sorted(p.items())) for e, p in sorted(labels.items())])
                             .encode("ascii")).hexdigest()
        if compare:
            trace["producer"] = compare_producer(h, n, edges, labels)
        highest = max(total["cap"], trace["cap"])
        total.update(trace)
        total["cap"] = highest
        print("order, matching, barrier, odd, parts, shared", stats, trace, fingerprint)
    assert total["cap"] == 3 and total["forms"] == 62892
    if compare:
        assert total["producer"] == 5241
    print("all occurrences", total)


if __name__ == "__main__":
    local()
    check("--compare" in sys.argv)
    expansion_checks()
