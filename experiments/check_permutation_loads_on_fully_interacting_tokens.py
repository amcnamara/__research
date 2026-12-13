"""Exercise both charge signs, the previous public word and the load guarantee."""

from collections import Counter
from itertools import permutations
from random import Random

from check_public_pairs_with_color_dependent_exclusions import (
    diagnose,
    lead,
    score,
    trap,
)
from permutation_loads_for_interacting_public_token_lists import (
    EveryOpposite,
    Selector,
    bound,
    cost,
    repair,
)
from public_pairs_with_color_dependent_exclusions import DifferentPartners
from public_pairs_with_color_dependent_exclusions import public as previous


def cross(v, a):
    hit = v.place(a)
    left = sorted(v.mate)
    right = list(map(v.mate.get, left))

    def buckets(side, rows):
        d = [[hit[i]] for i in rows]
        spare = [i for i in v.sites if int(v.pos[i] == a[i]) == side and i not in hit.values()]
        for b, x in enumerate(spare):
            d[b].append(x)
        return d

    X, Y = buckets(1, left), buckets(0, right)
    cross = set()
    for p, i in enumerate(left):
        for q, j in enumerate(right):
            I = sorted(set(X[q]) & v.dom[i])
            J = sorted(set(Y[p]) & v.dom[j])
            if p == q:
                u = left[(p + 1) % v.k]
                w = right[(p + 1) % v.k]
                cross.update((i, x, w, hit[w]) for x in I)
                cross.update((u, hit[u], j, y) for y in J)
            else:
                cross.add((i, hit[i], j, hit[j]))
                cross.update((i, x, j, y) for x in I or (hit[i],) for y in J or (hit[j],))
    active = {(i, x) for i, d in v.dom.items() for x in d if int(a[x] == v.pos[x]) == v.side[i]}
    assert active == {(i, x) for i, x, j, y in cross} | {(j, y) for i, x, j, y in cross}
    assert all(v.mate[i] != j for i, x, j, y in cross)
    assert sum(x == hit[i] and y == hit[j] for i, x, j, y in cross) == v.k * (v.k - 1)
    return cross


def real(b):
    rows, names, src, u, gap = trap(b, 3, 92783, True)
    v = DifferentPartners(rows)
    a = v.projection(0)
    extra = cross(v, a)
    frozen = diagnose(v, u, gap)
    old = v.unrank(0)
    assert not any(not any(old[abs(t)] == int(t > 0) for t in row) for row in rows)
    lane = {(t, i): lit for t, i, lit in v.leaf.values()}
    fresh = {tuple(sorted((lane[i, x], lane[j, y], names[3]))) for i, x, j, y in extra}
    assert len(fresh) == len(extra)
    faults = sum(not any(old[abs(t)] == int(t > 0) for t in row) for row in fresh)
    assert faults == v.k * (v.k - 1)
    out = list(rows) + sorted(fresh)
    rng = Random(78444)
    rng.shuffle(out)
    print("New terms", b, len(out), len(fresh), frozen, faults, flush=True)
    w = EveryOpposite(out)
    assert w.projection(0) == a and w.count == v.count
    assert len({(i, j) for i, x, j, y in w.edges}) == v.k * v.k
    print("Uniform bounds", b, w.trials, w.order, w.count, flush=True)
    if not b:
        assert previous(out) is None
        forced = EveryOpposite(out + [(names[2], names[3], names[4])])
        assert not forced.count and forced.unrank(0) is None
    for index in (0, w.count // 2, w.count - 1):
        word = w.unrank(index)
        x = score(word, out, names, src)
        assert sum(x) == w.k + 13 * b
        print("Rank", b, index, w.trace, flush=True)
        if not index:
            for side in (0, 1):
                model = Selector(word, out, side)
                print("Signs", b, side, model.labels, lead(model), flush=True)
            Selector.evaluate.cache_clear()


def means():
    # Compare the formula with literal continuations, including illegal hits.
    rng = Random(38260)
    count = 0
    for k in range(2, 8):
        T = list(range(k))
        dom = {i: set(T) - {i} for i in T}
        A = {
            (i, x): tuple((y, rng.randrange(1, 4)) for y in T if rng.randrange(2))
            for i in T
            for x in dom[i]
        }
        cells = {(i, x, y): v for (i, x), pairs in A.items() for y, v in pairs}
        mass = Counter()
        for (_, _, y), v in cells.items():
            mass[y] += v
        scale = 4 * k
        for prefix in range(k + 1):
            fixed = dict(enumerate(T[:prefix]))
            rest = set(T[prefix:])
            num, den = cost((k, T, mass), fixed, rest, A, scale, dom)
            direct = orders = 0
            for suffix in permutations(sorted(rest)):
                xs = T[:prefix] + list(suffix)
                h = sum(x not in dom[i] for i, x in enumerate(xs))
                direct += k * k * scale * h + sum(
                    (k * sum(cells.get((i, x, y), 0) for i, x in enumerate(xs)) - mass[y]) ** 2
                    for y in T
                )
                orders += 1
            assert num * orders == den * direct
            count += orders
    print("Conditional mean continuations", count, flush=True)


def needed():
    """At the first step the exact conditional minimum chooses the forbidden slot."""
    k, width = 330, 82
    T, X, Y = list(range(k)), set(range(k)), set(range(k, 2 * k))
    sites = set(range(2 * k + 13))
    dom = {i: sites - {i % k, k + i % k} for i in range(2 * k)}
    edges = [
        (0, x, k + (1 + y) % k, k + y)
        for x in range(1, k)
        for t in range(width)
        for y in ((x + t) % k,)
    ]
    assert all(x in dom[i] & X and y in dom[j] & Y for i, x, j, y in edges)
    cert = bound(k, dom, edges)
    assert cert[1:] == (1, 0, 10, 1)
    loads = {(0, x): tuple((k + (x + t) % k, 1) for t in range(width)) for x in range(1, k)}
    mass = Counter(y for i, x, j, y in edges)
    terms = [cost((k, T, mass), {0: x}, X - {x}, loads, 40, dom) for x in range(k)]
    assert len({den for num, den in terms}) == 1
    gap = min(n for n, d in terms[1:]) - terms[0][0]
    assert gap > 0
    # All remaining load matrices vanish. Derange indices 1 through k-1,
    # and fix the remaining hole before assigning the receivers.
    perm = {i: 1 + i % (k - 1) for i in range(1, k)} | {0: 0}
    assert cost((k, T, mass), perm, set(), loads, 40, dom)[0] <= 140 * k * k
    assert repair(perm, T, dom) == 1
    assert sorted(perm.values()) == T and all(x in dom[i] for i, x in perm.items())
    assert max(Counter(y for i, x, j, y in edges if perm[i] == x).values()) == 1
    print("Required hole", k, cert, gap, terms[0][1] * k * k, flush=True)


if __name__ == "__main__":
    means()
    needed()
    real(0)
    real(1)
