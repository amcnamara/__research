"""Test the literal ternary tables on the same demand IDs for both fields.

Independent of the planted flows, proposed field equations and K1 reader.
The signed tables themselves are inputs to this check, with a single known y.
The large syndrome product is not materialized here.
"""
from hashlib import sha256

from collections import defaultdict, Counter
from itertools import product
from random import Random
from shared_demand_sites_in_two_cubic_charge_graphs import Demands


def sample(k, m, scrambled):
    p = Demands(k) if m == 13 else Demands(k, spread=m)
    rng = Random(276373)
    perm = list(range(1, p.L + 1))
    if scrambled:
        rng.shuffle(perm)
    signs = {i: perm[2 * i - 1] for i in range(1, p.n + 1)}
    out = [tuple(sorted(signs[abs(a)] * (1 if a > 0 else -1) for a in row)) for row in p.rows]
    rng.shuffle(out)
    return p, signs, out


def reader(rows, *, multiple=False):
    # Seven forbidden corners on one scope specify the pad.
    scopes = defaultdict(set)
    for r in rows:
        scopes[frozenset(map(abs, r))].add(frozenset(-x for x in r if x < 0))
    pads, = [s for s, values in scopes.items() if len(values) == 7 and frozenset() not in values]
    nbr = defaultdict(set)
    triples = []
    for row in rows:
        if max(row) < 0 and frozenset(map(abs, row)) != pads:
            t = tuple(-x for x in row)
            triples.append(t)
            for x in t:
                nbr[x].update(set(t) - {x})
    views = defaultdict(list)
    for x, y in nbr.items():
        views[frozenset(y)].append(x)
    assert all(len(g) in (3, 5) for g in views.values())
    G = {x: tuple(sorted(g)) for g in views.values() for x in g}
    constraints = defaultdict(set)
    for t in triples:
        s = tuple(sorted(t, key=G.get))
        constraints[tuple(G[x] for x in s)].add(s)
    shifts = defaultdict(dict)
    for row in rows:
        if sum(abs(x) in G for x in row) != 2:
            continue
        a, b = sorted(x for x in row if abs(x) in G)
        if G[abs(a)] == G[abs(b)]:
            continue
        assert a < 0 < b
        d, = (x for x in row if abs(x) not in G)
        relation = shifts[G[-a], G[b], abs(d)]
        assert relation.setdefault((-a, int(d < 0)), b) == b
    show_groups(rows, G, pads)
    equations = {3: [], 5: []}
    value = {}
    for tags, forbidden in constraints.items():
        q, = set(map(len, tags))
        joint = set(product(*tags)) - forbidden
        assert len(joint) == q * q
        for i, g in enumerate(tags):
            if g in value:
                continue
            h = tags[i - 1]
            # Swap the second coordinate while preserving the third.
            u = {t[i]: t[i - 2] for t in joint if t[i - 1] == h[0]}
            v = {t[i - 2]: t[i] for t in joint if t[i - 1] == h[1]}
            assert len(u) == len(v) == q
            x = g[0]
            order = {}
            for j in range(q):
                assert x not in order
                order[x] = j
                x = v[u[x]]
            assert x == g[0]
            value[g] = order
        w = [tuple(value[g][x] for g, x in zip(tags, t)) for t in joint]
        from_square(q, tags, w, equations[q])
    for (g, h, d), perm in shifts.items():
        q = len(g)
        assert len(perm) == 2 * q and len(h) == q
        tuples = [(value[g][i], value[h][perm[i, b]], b) for i in g for b in (0, 1)]
        from_square(q, (g, h, d), tuples, equations[q])
    return {q: residual(q, r, multiple=multiple) for q, r in equations.items()}, pads, value


def from_square(q, tags, tuples, out):
    assert len(set(tags)) == 3
    (a, b, c), = [(a, b, c) for a, b, c in product(range(q), repeat=3)
                  if all((x + a * y + b * z + c) % q == 0 for x, y, z in tuples)]
    assert a and b
    out.append(dict(zip((*tags, -1), (1, a, b, c))))


def residual(q, eq, *, multiple=False):
    basis = {}
    live = []
    for e in eq:
        while True:
            g = max((t for t, x in e.items() if x and isinstance(t, tuple)), default=None)
            if g is None:
                if any(e.values()):
                    live.append({i: v for i, v in e.items() if v})
                break
            v = e[g]
            if g not in basis:
                basis[g] = {i: a * pow(v, -1, q) % q for i, a in e.items() if a}
                break
            for t, a in basis[g].items():
                e[t] = (e.get(t, 0) - v * a) % q
    if multiple:
        return tuple(live), basis
    u, = live
    return u, basis


def tell(rows, known):
    # Deterministic Boolean propagation, with selectors known only from literal statements.
    while True:
        n = len(known)
        for row in rows:
            if any(known.get(abs(x)) == int(x > 0) for x in row):
                continue
            open_ = [x for x in row if abs(x) not in known]
            assert open_
            if len(open_) == 1:
                x, = open_
                known[abs(x)] = int(x > 0)
        if n == len(known):
            return known


def show_groups(rows, G, pads):
    # A vertex partition is a hypothesis until all local clauses are checked.
    expand = defaultdict(list)
    scope = defaultdict(set)
    for r in rows:
        for x in r:
            scope[abs(x)].add(r)
        if r[0] < 0 < r[1] and -r[0] not in G:
            for y in r[1:]:
                expand[y].append((r[1], r[2], -r[0]))
    for g in set(G.values()):
        names = set(g)
        if len(g) == 5:
            for _ in range(3):
                options = {
                    z for t in names for x,
                    y,
                    z in expand[t] if x in names and y in names and z not in names}
                z, = options
                names.add(z)
        assert len(names) == (3 if len(g) == 3 else 8)
        tests = {r for i in names for r in scope[i] if set(map(abs, r)) <= names | pads}
        choices = Counter()
        for state in product((0, 1), repeat=len(names)):
            a = dict(zip(names, state))
            if all(any(a.get(abs(x), 0) == (x > 0) for x in r) for r in tests):
                choices[tuple(x for x in g if a[x])] += 1
        assert choices == Counter((x,) for x in g)


def extend(rows, basis, values, control):
    answer = dict(control)
    for q, (_, data) in basis.items():
        chosen = {**control, -1: 1}
        for key in sorted(k for k in values if len(k) == q):
            eq = data.get(key, {key: 1})
            assert eq[key] == 1
            digit = (-sum(c * chosen[x] for x, c in eq.items() if x != key)) % q
            chosen[key] = digit
            for j in key:
                answer[j] = int(values[key][j] == digit)
    tell(rows, answer)
    for r in rows:
        for x in r:
            answer.setdefault(abs(x), 0)
    assert all(any(answer[abs(x)] == (x > 0) for x in r) for r in rows)
    return answer


def demo(n, k, scrambled, swap=False):
    p, ids, rows = sample(k, n, scrambled)
    if swap:
        # Redirect precisely the two signs for five possible values to a different site.
        fresh = ids[p.frees[0][0][0]]
        target = ids[6]
        old = {ids[i] for (q, _), g in p.real.items() if q == 5 for i in g}

        def decoy(r):
            if target not in map(abs, r) or not any(-x in old for x in r):
                return r
            return tuple(sorted((fresh if x > 0 else -fresh) if abs(x) == target else x for x in r))
        modified = list(map(decoy, rows))
        assert sum(a != b for a, b in zip(modified, rows)) == 10
        rows = modified
    basis, pads, values = reader(rows)
    for q, (_, data) in basis.items():
        assert sum(len(g) == q for g in values) == 302 + n
        assert len(data) == 201 + n
    r = {q: d for q, (d, _) in basis.items()}
    S = set(r[3]) | set(r[5])
    assert len(S) == n + 2 + swap and len(set(r[3]) ^ set(r[5])) == 2 * swap
    assert all(len(set(eq.values())) == 1 for eq in r.values())
    assert set(r[3]) == {ids[i] for i in p.source}
    assert -1 not in S
    for bit in (0, 1):
        # Only the tested marker value is prescribed to the Boolean side.
        forced = tell(rows, {ids[2]: bit, **dict.fromkeys(pads, 0)})
        unknown = sorted(S - forced.keys())
        assert len(unknown) == n + swap
        assert sorted(forced[i] for i in S & forced.keys()) == sorted((k, bit))
        counts = Counter()
        restored = []
        for digits in product((0, 1), repeat=len(unknown)):
            a = {**forced, **dict(zip(unknown, digits))}
            ok = [q for q, t in r.items() if sum(a[x] * v for x, v in t.items()) % q == 0]
            counts.update(ok)
            if len(ok) == 2:
                counts[15] += 1
                if not swap and bit != k:
                    assert sum(digits) == 14
                if not swap or not restored:
                    solution = extend(rows, basis, values, a)
                    restored.append(tuple(solution[ids[i]] for i in range(1, p.n + 1)))
        if not swap:
            expected = (2731, 1574, 1) if k == bit else (2730, 1430, 0)
            if n == 14:
                expected = (5462, 3381, 14) if k and bit else (5461, 3004, 1)
            assert tuple(counts[q] for q in (3, 5, 15)) == expected
            assert len(restored) == counts[15]
        elif bit != k:
            assert (counts[3], counts[5], counts[15]) == (2 * 2730, 2 * 1430, 990)
        else:
            assert counts[15] == 1013
        digest = sha256(bytes(restored[0])).hexdigest() if restored and n == 14 and bit != k else "-"
        print(n, k, bit, scrambled, swap, [counts[q] for q in (3, 5, 15)], len(restored), digest)


if __name__ == '__main__':
    for scramble in (False, True):
        for n in (13, 14):
            for k in (0, 1):
                demo(n, k, scramble)
    for k in (0, 1):
        demo(13, k, True, True)
