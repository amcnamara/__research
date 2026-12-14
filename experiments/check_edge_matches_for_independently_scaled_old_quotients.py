"""Actual full old quotients, with no graph, scales or label types at input."""

from array import array
from collections import Counter
from itertools import combinations, product
from random import Random

from reading_a_coloring_from_scaled_demand_quotients import (
    add, ordered, read_arm, read_pair, requested, worst)


PALETTE = [(0, 0), (1, 1), (0, 1)]
PALETTE += [x for x in product(range(3), range(5)) if x not in PALETTE]


def cycles(q, edges, rng):
    # Each chord with respect to the first star supplies its own pivot.
    result = []
    for i, j in edges:
        if i:
            a = rng.randrange(1, q)
            result.append({(0, i): a, (i, j): a, (0, j): -a % q})
    return result


def first(q, edges, rows, n):
    seen = {}
    for row in rows:
        total = [0]*n
        for (i, j), z in row.items():
            seen.setdefault((i, j), z)
            total[i] += z
            total[j] -= z
        assert not any(x % q for x in total)
    assert set(seen) == set(edges) and len(rows) == len(edges)-n+1
    return seen


def print_old(q, edges, value, layout, checked_scales=False):
    n = len(value)
    d = len(edges)
    slots = list(range(256*d))
    Random(layout).shuffle(slots)
    rng = Random(5537+q)
    rows = [array('B', [0])*len(slots) for _ in range(n)]
    word = array('B', [0])*len(slots)
    # Arbitrary invertible mixing of star and free-scalar coefficient lines.
    units = [tuple([rng.randrange(q) for _ in range(i)]+[1]+[0]*(n-1-i))
             for i in range(n)]
    v = [(0,)*n]+units[:-1]
    basis = cycles(q, edges, rng)
    coefficients = first(q, edges, basis, n)

    def put(name, col, a, scalar):
        for r, z in zip(rows, col):
            r[name] = (scalar*z) % q
        word[name] = scalar*a % q

    for name, (i, j) in zip(slots, edges):
        scale = coefficients[i, j] if checked_scales else rng.randrange(1, q)
        put(name, add(q, v[i], v[j], -1), value[i]-value[j], scale)
    for k, i in enumerate(range(128*d, 256*d) if q == 3 else range(d, 128*d)):
        # The first-nonzero rule on the basis e_0-e_i.
        scale = 1 if not k else -1
        put(slots[i], units[-1], 1, scale if checked_scales else rng.randrange(1, q))
    return rows, word, dict(zip(edges, slots)), (basis, v)


def transported(edges, names, rows, word, witness, value, permutation):
    # Hold every observed index fixed and reidentify its abstract endpoints.
    basis, v = witness
    n = len(value)
    p = permutation
    new = []
    for row in basis:
        new.append({ordered(p[i], p[j]): z if p[i] < p[j] else -z % 5
                    for (i, j), z in row.items()})
    against = first(5, edges, new, n)
    for i, j in edges:
        slot = names[ordered(p[i], p[j])]
        scale = against[i, j]
        assert tuple(r[slot] for r in rows) == tuple(
            scale*(a-b) % 5 for a, b in zip(v[p[i]], v[p[j]]))
        assert word[slot] == scale*(value[p[i]]-value[p[j]]) % 5


def flip(n, a, b):
    v = list(range(n))
    v[a], v[b] = v[b], v[a]
    return v


def trial(n, u, values, extra=(), shared=False, rivals=(), checked=False):
    edges = [e for e in combinations(range(n), 2) if e[0] < u or e in extra]
    arms, names = {}, {}
    for i, q in enumerate((3, 5)):
        value = [x[i] for x in values]
        rows, word, names[q], witness = print_old(
            q, edges, value, 2873+(0 if shared else q), checked)
        if checked and q == 5:
            for p in rivals:
                transported(edges, names[q], rows, word, witness, value, p)
        arms[q] = read_arm(q, rows, word)
        assert len(arms[q].universal) == u
        assert set(arms[q].edges) == set(names[q].values())
    rev = {slot: e for e, slot in names[3].items()}
    asks = requested(arms[3])
    assert len(set(asks)) == len(asks) <= worst(n)
    if u == n <= 15:
        assert len(asks) == (2*n)//3
    if u <= 13 and n > u:
        assert len(asks) == max(n-u-1, (n+u-1)//3)
    if u == 14 and n > u:
        assert len(asks) == 9
    prices = []
    for p in [list(range(n)), *rivals]:
        assert {ordered(p[i], p[j]) for i, j in edges} == set(edges)
        transcript = []

        def transport(label):
            transcript.append(label)
            i, j = rev[label]
            other = names[5][ordered(p[i], p[j])]
            if shared and p == list(range(n)):
                assert label == other
            return other

        result = read_pair(arms[3], arms[5], transport)
        assert tuple(transcript) in ((), asks)
        direct = [(values[i][0], values[p[i]][1]) for i in range(n)]
        bad = sum(direct[i] == direct[j] for i, j in edges)
        assert bool(result) == (bad == 0)
        if result:
            assert len(result.vertices) == n-12
            colors = dict(zip(result.vertices, result.colors))
            assert all(x in range(3) for x in colors.values())
            assert all(colors[i] != colors[j] for i, j in result.edges)
            assert all(result.joint[i] != result.joint[j] for i, j in arms[3].edges.values())
            assert len(result.edges) == len(edges)-12*(n-12)-66
        prices.append(bad)
    print("join", n, u, len(word), "shared", shared, "first", checked,
          "requests", len(asks), "collisions", prices)
    return prices


def lower_counts():
    # Check all degree-count relaxations of a mark pattern through order 60.
    # Only the number of touched universal vertices and incident degrees enter.
    counts = Counter()
    for n in range(12, 61):
        budgets = []
        for u in ([n] if n <= 15 else [12, 13]):
            w = n-u
            best = n
            for h in range(max(w-1, 0), n if w else 1):
                for k in range(n-h):
                    # Degree-one universals are at most k+h. The others
                    # that are touched cost at least two incidences apiece.
                    for single in range(min(u, k+h)+1):
                        counts['tested'] += 1
                        if single+2*max(0, u-single-1) <= h+2*k:
                            best = min(best, k+h)
            budgets.append(best)
        assert max(budgets) == worst(n)
    print("tested mark counts", counts['tested'])


if __name__ == "__main__":
    lower_counts()
    assert trial(15, 15, PALETTE, shared=True) == [0]
    assert trial(15, 15, PALETTE, rivals=[flip(15, 0, 1)], checked=True) == [0, 2]
    assert trial(16, 16, PALETTE+[PALETTE[0]]) == [1]
    for u, n in ((12, 28), (13, 19)):
        # Interchanging two nonuniversal vertices creates a color on a
        # universal vertex. A separate exchange also breaks a universal pair.
        colors = PALETTE[2:2+u]+[PALETTE[0], PALETTE[1]]+[PALETTE[0]]*(n-u-2)
        p = trial(n, u, colors, rivals=[flip(n, u, u+1)], checked=True)
        assert p[0] == 0 and p[1] > 0
        p = trial(n, u, PALETTE[:u]+[PALETTE[u]]*(n-u),
                  rivals=[flip(n, 0, 1)], checked=True)
        assert p[0] == 0 and p[1] > 0
    assert trial(16, 14, PALETTE[:14]+[PALETTE[14]]*2,
                 rivals=[flip(16, 14, 15)], checked=True) == [0, 0]
    assert trial(16, 14, PALETTE+[PALETTE[0]]) == [1]
    # A nonempty old graph with no additional universal vertex.
    assert trial(17, 12, PALETTE[:12]+PALETTE[12:]+PALETTE[12:14],
                 extra={(12, 13), (13, 14), (14, 15), (15, 16)}) == [0]
