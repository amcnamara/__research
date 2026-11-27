"""Check confluence and guard peeling against exact affine messages and orders."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random


def dot(x, y):
    return (x & y).bit_count() & 1


def feasible(word, pole):
    return all(dot(word, row) == sign for row, sign in pole)


def flat(values):
    support = [i for i, x in enumerate(values) if x]
    if not support:
        return True
    origin = support[0]
    direction = {x ^ origin for x in support}
    return all(x ^ y in direction for x in direction for y in direction)


def messages(guards, n, pin):
    full = (1 << len(guards)) - 1
    words = list(range(1 << n))
    tables = {}
    for mask in range(full+1):
        rows = sorted({row for i, guard in enumerate(guards) if not mask >> i & 1
                       for pole in guard for row, _ in pole})
        value = {}
        keys = []
        for y in words:
            key = tuple(dot(y, row) for row in rows)
            ways = int(feasible(y, pin))
            for i, guard in enumerate(guards):
                if mask >> i & 1:
                    ways *= sum(feasible(y, pole) for pole in guard)
            value[key] = value.get(key, 0) + ways
            keys.append(key)
        tables[mask] = [value[k] for k in keys]
    return tables


def order_control():
    rng = Random(833)
    # Count reachability by all-good prefixes, then check every possible greedy tie.
    cases = {mode: [0, 0] for mode in ('support', 'count')}
    early_dead = 0
    for _ in range(105):
        n, m = 4, 4
        guards = [tuple([[(rng.randrange(1,1 << n), rng.randrange(2))
                          for _ in range(rng.randrange(3))] for _ in range(2)]) for i in range(m)]
        pin = [(rng.randrange(1,1 << n), rng.randrange(2)) for _ in range(rng.randrange(2))]
        tables = messages(guards, n, pin)
        for mode in cases:
            allowed = {s for s,v in tables.items() if flat(v) and
                       (mode == 'support' or len(set(v)-{0}) <= 1)}
            @lru_cache(None)
            def outcomes(s):
                if s == (1 << m) - 1:
                    return {True}
                children = [s | (1<<i) for i in range(m) if not s>>i & 1 and (s | (1<<i)) in allowed]
                if not children:
                    return {False}
                return set().union(*(outcomes(t) for t in children))
            final = outcomes(0)
            assert len(final) == 1
            cases[mode][int(next(iter(final)))] += 1
            early_dead += int(not final.pop())
    assert early_dead and all(all(entries) for entries in cases.values())
    return cases


def span(rows):
    v = {0}
    for row in rows:
        v |= {s ^ row for s in v}
    return v


def native_control():
    rng = Random(1419)
    matched = losses = 0
    for _ in range(35):
        n, m = 6, 4
        guards = []
        for i in range(m):
            sites = list(range(n))
            rng.shuffle(sites)
            guard = ([], [])
            for j in range(rng.randrange(1,4)):
                guard[rng.randrange(2)].append(((1<<sites[2*j]) ^ (1<<sites[2*j+1]), rng.randrange(2)))
            guards.append(guard)
        for g, guard in enumerate(guards):
            future = span([row for i, other in enumerate(guards) if i != g
                           for pole in other for row, _ in pole])
            free = [not ((span([row for row, _ in pole]) & future) - {0}) for pole in guard]
            signatures = {}
            for y in range(1<<n):
                key = tuple(dot(y, z) for z in sorted(future))
                signatures[key] = signatures.get(key, 0) + sum(feasible(y, pole) for pole in guard)
            values = [signatures[tuple(dot(y,z) for z in sorted(future))] for y in range(1<<n)]
            assert flat(values) == any(free)
            assert (len(set(values)) == 1) == all(free)
            matched += 1
        remain = set(range(m))
        while True:
            removed = False
            for i in sorted(remain):
                rows = span([row for j in remain-{i} for pole in guards[j] for row, _ in pole])
                if any(not ((span([r for r,b in p]) & rows)-{0}) for p in guards[i]):
                    remain.remove(i)
                    removed = True
                    break
            if not removed:
                break
        def min_cost(keep):
            return min(sum(min(sum(not (dot(y,r)==b) for r,b in p) for p in guards[i])
                           for i in keep) for y in range(1<<n))
        assert min_cost(range(m)) == min_cost(remain)
        residual = sum(len(p) for i in remain for p in guards[i])
        assert min_cost(range(m)) <= F(residual,4)
        losses += 1
    return matched, losses


if __name__ == '__main__':
    print("Failed and successful orders by message criterion:", order_control())
    print("Native local tests and core optimum comparisons:", native_control())
