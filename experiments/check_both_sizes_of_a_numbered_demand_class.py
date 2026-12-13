"""Check the two-sided threshold, a weakened pair and record-only first choices."""

import sys
from array import array
from collections import defaultdict, Counter
from itertools import product
from random import Random
from types import SimpleNamespace

from check_shared_demand_supports_without_a_literal_chart import solve, necessary, record
from check_shuffled_diagonal_supports_of_shared_demands import needed, pairs
from shuffled_diagonal_supports_of_shared_demands import from_pairs
from two_injections_for_growing_cubic_charge_demands import Injections


def decode(p, i):
    row = p.rows[i]
    scope = sorted(map(abs, row))
    assert len(set(scope)) == 3
    record = {}
    for values in product(range(2), repeat=3):
        a = dict(zip(scope, values))
        if any(a[abs(x)] == (x > 0) for x in row):
            record[values] = 2*p.n+7*i+len(record)
    assert len(record) == 7
    return scope, record


def readings(p, names, ids, worlds):
    by_event = defaultdict(set)
    cols = defaultdict(int)
    for i in names:
        for k, a in enumerate(worlds):
            cols[2*(i-1)+a[i]] |= 1 << k
    for j in ids:
        scope, lookup = decode(p, j)
        for k, a in enumerate(worlds):
            hit = lookup[tuple(a[x] for x in scope)]
            cols[hit] |= 1 << k
    u = (1 << len(worlds))-1
    for label, mask in cols.items():
        if mask != u and mask:
            by_event[mask].add(label)
    return by_event


def profile(events, num):
    both = max(min(len(v), len(events.get(((1 << num)-1) ^ x, ()))) for x, v in events.items())
    return max(len(v) for x, v in events.items() if x.bit_count()*2 >= num), both


def alphabet(p, q, j, signs):
    e = p.source[j]
    rg = p.real[q, e]
    sg = p.shift[q, e]
    scope = set(rg+sg)
    for (g, i), z in p.prefix.items():
        if g == rg or g == sg:
            scope.add(z)
    ids = [i for i, c in enumerate(p.rows) if set(map(abs, c)) <= scope | {
        3, j} and set(map(abs, c)) & scope]
    worlds = []
    for b, col in product(signs, range(q)):
        a = {3: 0, j: b}
        for g, value in ((rg, col), (sg, (col-b) % q)):
            a.update({x: int(k == value) for k, x in enumerate(g)})
            for k in range(1, q-1):
                if (g, k) in p.prefix:
                    a[p.prefix[g, k]] = int(value <= k)
        worlds.append(a)
    assert len(ids) == (14 if q == 3 else 58)
    groups = readings(p, scope, ids, worlds)
    print(q, j, signs, "rows", len(ids), profile(groups, len(worlds)))
    return groups


def order(p):
    result = []
    for i in range(p.nsites):
        loc = (11*i+12) % p.nsites
        bit = i % 2
        token = (1-bit, (7*i+3) % p.size)
        row = p.links[token, loc]
        scope, lookup = decode(p, row)
        wanted = 6+loc
        assert set(scope) == {3, wanted, p.edge_bits[token][loc]}
        label, = (z for key, z in lookup.items()
                  if not key[scope.index(3)] and key[scope.index(wanted)] == bit)
        result.append((label, wanted, bit))
    return result


def call(sign, marker):
    p = Injections(sign)
    target = order(p)
    assert all(a >= 2*p.n for a, _, _ in target)
    prefix = {a: i for i, (a, _, _) in enumerate(target)}
    # Put these 43 named records strictly before all literals.
    tail = array("I", range(len(target), p.L))
    Random(73891).shuffle(tail)
    perm = array("I", (prefix[i] if i in prefix else tail.pop() for i in range(p.L)))
    stream = array("Q", ((a << 34) | (b << 4) | mask for a, b, mask in needed(p, marker, perm)))
    if sign == 0 and marker == 1:
        omit(stream, perm[2*target[0][1]-2])
    tabs = {}
    for ids, g in necessary(p.rows, marker).items():
        record(tabs, tuple(perm[i] for i in ids), g)
    print("created", sign, marker, len(stream), len(tabs), flush=True)
    ids, groups, spec, values, bounds, joint, stats = solve(p.L, stream, tabs)
    assert ids == tuple(range(43))
    for (a, b), (x, d, bit) in zip(groups, target, strict=True):
        assert perm[x] == a[0] and len(a) == len(b) == 16
        assert perm[2*d-2+bit] in a and perm[2*d-1-bit] in b
    for q, (s, r) in spec.items():
        assert s == tuple(1-2*bit for _, _, bit in target)
        assert r == (43+sign+marker) % q
    assert bounds == (15, 28)
    expected = [v for v in range(44) if not (v-43-sign-marker) % 15]
    assert list(values) == expected
    assert joint == ([28-13*sign] if marker == sign else [])
    print("verified", sign, marker, expected, bounds, joint, stats)


def tokens(p, n, site):
    assert n in (30, 43)
    incoming = {a: p.edge_bits[a][site] for a in p.edge_bits}
    dest = 6+site
    # The projection of a uniform injection at this site. Duplicate rows for fair free signs.
    worlds = []
    for label in incoming:
        a = {x: int(key == label) for key, x in incoming.items()}
        a[3] = 0
        a[dest] = label[0]
        worlds.extend([a, a])
    for b in (0, 1):
        worlds.extend([{3: 0, dest: b, **dict.fromkeys(incoming.values(), 0)}]*(n-30))
    assert len(worlds) == 2*n
    links = [p.links[label, site] for label in incoming]
    avoid = [row for (*_, k), row in p.exclude.items() if k == site]
    events = readings(p, set(incoming.values()) | {dest}, links+avoid, worlds)
    for sign in (0, 1):
        w = sum(1 << i for i, a in enumerate(worlds) if a[dest] == sign)
        assert len(events[w]) == 16
        assert 2*dest-2+sign in events[w]
    assert profile(events, len(worlds)) == (16, 16)
    print("site", n, len(worlds), len(links+avoid), profile(events, len(worlds)))


def chain(p, n):
    # Full pool takes genuine initial segments and recloses each at its new last leaf.
    rows = []
    live = []
    for token in ((0, 0), (0, 1)):
        leaves = p.edge_bits[token][:n]
        pref = p.prefix_bits[token][:n-2]
        live.append((leaves, pref))
        first = p.privates[token, 1]
        rows.extend(p.rows[first:first+4*(n-2)])
        rows.extend(((pref[-1], leaves[-1], 3), (-pref[-1], -leaves[-1], 3)))
        if n == 43:
            assert rows[-2:] == p.rows[first+4*(n-2):first+4*(n-2)+2]
    rows.extend(p.rows[p.exclude[0, 0, 1, i]] for i in range(n))
    worlds = []
    for i, j in product(range(n), repeat=2):
        if i == j:
            continue
        a = {3: 0}
        for (leaves, pref), hit in zip(live, (i, j)):
            a.update({x: int(pos == hit) for pos, x in enumerate(leaves)})
            a.update({x: int(pos >= hit) for pos, x in enumerate(pref, 1)})
        worlds.append(a)
    temp = SimpleNamespace(rows=rows, n=p.n)
    classes = readings(temp, set(worlds[0])-{3}, range(len(rows)), worlds)
    assert profile(classes, len(worlds)) == (5, 5)
    print("chain", n, len(worlds), len(rows), profile(classes, len(worlds)))


def reduced_basis(eqs):
    base = {}

    def reduce(x):
        for piv in sorted(base, reverse=True):
            if x >> piv & 1:
                x ^= base[piv]
        return x
    for x in eqs:
        while x:
            i = x.bit_length()-1
            if i not in base:
                base[i] = x
                break
            x ^= base[i]
    assert reduce(1)
    return reduce


def force(p, names, ids, fixed):
    # Local identifiers are original labels. Zero in the linear indexing means one.
    ids = tuple(ids)
    clauses = []
    for i in ids:
        scope, record = decode(p, i)
        clauses.append((scope, {z: dict(zip(scope, v)) for v, z in record.items()}))
    labels = {2*(i-1)+b for i in names for b in (0, 1)}
    labels.update(z for _, record in clauses for z in record)
    raw = {z: 1 << i for i, z in enumerate(sorted(labels), 1)}

    def literal(i, b):
        if i in fixed:
            return int(fixed[i] == b)
        return raw[2*(i-1)+b]

    def solve(keep):
        eqs = [1 ^ literal(i, 0) ^ literal(i, 1) for i in names]
        for scope, R in clauses:
            eqs += [raw[z] for z in R if z not in keep]
            eqs.append(1 ^ sum(raw[z] for z in R))
            for i in scope:
                eqs.append(literal(i, 1) ^ sum(raw[z] for z, a in R.items() if a[i]))
        red = reduced_basis(eqs)
        return {z: red(x) for z, x in raw.items()}

    def consistent(a, known):
        return all(v == known.get(i, v) for i, v in a.items())
    active = {z for _, R in clauses for z, a in R.items() if consistent(a, fixed)}
    while True:
        before = len(active)
        for var in sorted(names):
            possible = set()
            for b in (0, 1):
                pins = {**fixed, var: b}
                live = [{z: a for z, a in R.items() if z in active and consistent(a, pins)}
                        for _, R in clauses]
                # Pin-filtered record rows vanish at second order. Project once.
                mzero = {(i, t) for (scope, _), R in zip(clauses, live) for i in scope for t in (0, 1)
                         if all(a[i] != t for a in R.values())}
                # This pass eliminates diagonals only.
                keep = {z for R in live for z, a in R.items() if mzero.isdisjoint(a.items())}
                values = solve(keep)
                possible.update(z for z in keep if values[z])
            active &= possible
        if len(active) == before:
            break
    out = solve(active)
    classes = Counter(out.values())
    return max(min(v, classes[x ^ 1]) for x, v in classes.items() if x > 1), out


def tight(p):
    g = alphabet(p, 5, 1, (0,))
    e = p.source[1]
    rg = p.real[5, e]
    sg = p.shift[5, e]
    scope = set(rg+sg)
    scope.update(z for (a, _), z in p.prefix.items() if a == rg or a == sg)
    ids = [i for i, c in enumerate(p.rows) if set(map(abs, c)) <= scope | {
        1, 3} and set(map(abs, c)) & scope]
    limit, out = force(p, scope, ids, {3: 0, 1: 0})
    print("bound", limit)
    for x in (7, 28, 24, 3):
        c, = {out[u] for u in g[x]}
        assert c > 1 and {out[u] for u in g[31 ^ x]} == {c ^ 1}
        assert len(g[x]) == (13 if x in (7, 28) else 10)
        print("mask", x, len(g[x]), "identical reduced forms")
    assert limit == 10


def omit(stream, copy):
    changed = []

    def weaken():
        for u, v, m in pairs(stream):
            if (u, v) == (0, copy):
                assert m == 9
                changed.append(1)
                yield u, v, 11
            else:
                yield u, v, m
    picked = from_pairs(weaken())
    print("without", len(changed), tuple(map(len, picked.choices())), picked.choices()[0][:4])
    assert changed == [1] and picked.choices() == (tuple(range(1, 43)),)


def vertex(p, q):
    v = p.source[1][0]
    ids = [i for i, o in enumerate(p.where) if o == (q, v) and all(x < 0 for x in p.rows[i])]
    assert len(ids) == q*q*(q-1)
    for beta in (0, 1):
        worlds = []
        triples = []
        for xyz in product(range(q), repeat=3):
            a = p.view(q, v, beta, xyz)
            if all(any(not a[-x] for x in p.rows[i]) for i in ids):
                worlds.append(a)
                triples.append(xyz)
        assert len(worlds) == q*q
        atom = readings(p, [], ids, worlds)
        edges = {sum(1 << k for k, t in enumerate(triples) if choice >> t[i] & 1)
                 for i in range(3) for choice in range(1, (1 << q)-1)}
        assert not atom.keys() & edges
        assert sum(len(v) for m, v in atom.items() if 2*m.bit_count() >= q*q) == (100 if q == 5 else 0)
        print("vertex", q, beta, len(atom), "distinct from", len(edges), "edge masks")


def local():
    p = Injections(0)
    for q in (3, 5):
        vertex(p, q)
        for j, signs, expect in ((1, (0,), ((3, 3), (13, 10))), (1, (1,), ((3, 3), (8, 6))),
                                 (6, (0, 1), ((1, 1), (6, 5)))):
            events = alphabet(p, q, j, signs)
            assert profile(events, q*len(signs)) == expect[int(q == 5)]
    tight(p)
    for n in (30, 43):
        tokens(p, n, 12)
        chain(p, n)


if __name__ == "__main__":
    local()
    if "--joined" in sys.argv:
        for sign, marker in product((0, 1), repeat=2):
            call(sign, marker)
