"""Derive a negative moment direction from the original signed clauses.

This is the compressed clause stage. The input of certificate() has no
pigeon, color, gate, padding or supplied lane labels. A miss is inconclusive.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from rechecking_the_cubic_encoder_after_a_tentative_sat_pin import Pigeons, holds


def truth(scope, vals, clause):
    return any(vals[scope.index(abs(q))] == int(q > 0) for q in clause)


def restrictions(rows, pins):
    """Collect consequences on at most three free sites. Pins are literals."""
    pins = set(pins)
    assert not any(-a in pins for a in pins)
    while True:
        residual = {tuple(q for q in c if -q not in pins) for c in rows
                    if not pins.intersection(c)}
        by_scope = defaultdict(list)
        for c in residual:
            by_scope[tuple(sorted(map(abs, c)))].append(c)
        tables = {}
        forced = set()
        for scope in by_scope:
            clauses = [c for r in range(len(scope)+1) for sub in combinations(scope, r)
                       for c in by_scope.get(sub, ())]
            good = [v for v in product(range(2), repeat=len(scope))
                    if all(truth(scope, v, c) for c in clauses)]
            if not good:
                return None
            tables[scope] = good
            for i, z in enumerate(scope):
                if len({t[i] for t in good}) == 1:
                    forced.add(z if good[0][i] else -z)
        if not forced:
            return pins, tables
        if any(-a in forced for a in forced):
            return None
        pins.update(forced)


def certificate(rows, mark):
    """Prove an exact aggregate violation, using only consequences of the tables."""
    info = restrictions(rows, [mark])
    if info is None:
        return 'local'
    pins, tables = info
    graph = defaultdict(set)
    eqs = Counter()
    identities, links = 0, []
    for scope, good in tables.items():
        r = len(scope)
        if r == 2 and set(good) == {(1, 0), (0, 1)}:
            eqs[0] += 1
            eqs.subtract(scope)
            identities += 1
        if r == 2 and set(good) == {(0, 0), (1, 1)}:
            links.append(scope)
        if r == 3:
            for j in range(3):
                if all(sum(v) == 2*v[j] for v in good):
                    eqs[scope[j]] += 2
                    eqs.subtract(scope)
                    identities += 1
        for i, j in combinations(range(r), 2):
            if all(not (v[i] and v[j]) for v in good):
                a, b = scope[i], scope[j]
                graph[a].add(b)
                graph[b].add(a)

    # Closed common neighborhoods give a short list of candidate cliques.
    directions = set()
    for a, ns in graph.items():
        for b in ns:
            u = (ns & graph[b]) | {a, b}
            if len(u) >= 4 and all(u-{x} <= graph[x] for x in u):
                directions.add(frozenset(u))
    # Subtract the squared norm of e_0 minus each clique sum.
    for s in directions:
        eqs[0] -= 1
        eqs.update(s)
    for a, b in links:
        if eqs[a] > eqs[b]:
            a, b = b, a
        eqs.update({a: 1, b: -1})
    return (len(pins), identities, len(links), Counter(map(len, directions)),
            {k: v for k, v in eqs.items() if v}, len(eqs)-1)


def test(q, sign):
    p = Pigeons(sign, q)
    rng = Random(451101+q+sign)
    tags = list(range(1, p.n+1))
    rng.shuffle(tags)

    def rename(x):
        return tags[abs(x)-1] * (1 if x > 0 else -1)

    marker = rename(2 if sign else -2)

    def scramble(clauses):
        rows = [tuple(map(rename, rng.sample(c, len(c)))) for c in clauses]
        rng.shuffle(rows)
        return rows

    rows = scramble(p.rows)
    right = certificate(rows, marker)
    wrong = certificate(rows, -marker)
    assert wrong == (5, (q-1)*(q+1), q+1, Counter({q+1: q}), {0: 1}, (2*q-1)*(q+1))
    assert right[4] == {0: -q, rename(1): q+1}
    # Check the real pin with no auxiliary data. The marker is the only
    # possibly nonzero variable of this concrete clause assignment.
    actual = {z: int(z == marker) for z in tags}
    assert all(holds(c, actual) for c in rows)

    # A single deleted exclusion permits the two first pigeons to collide.
    # This control uses producer fields solely to construct the changed file.
    lost = tuple(-p.lanes[i][0][0] for i in range(2))+(3,)
    assert p.rows.count(lost) == 1
    fewer = scramble(c for c in p.rows if c != lost)
    a = {z: 0 for z in tags}
    a[rename(1)] = 1
    a[abs(marker)] = int(marker < 0)
    for idx, (colors, flags) in enumerate(p.lanes):
        color = max(0, idx-1)
        a[rename(colors[color])] = 1
        for z in flags[1:color+1]:
            a[rename(z)] = 1
    assert all(holds(c, a) for c in fewer) and not all(holds(c, a) for c in rows)
    broken = certificate(fewer, -marker)
    assert any(broken[4].get(z, 0) for z in tags) or broken[4].get(0, 0) <= 0
    print("q, forced, rows, rejected certificate, real residual, deleted-pair cliques",
          q, sign, len(rows), wrong, right[4], broken[3])


if __name__ == '__main__':
    for width in (23, 27):
        for bit in (0, 1):
            test(width, bit)
