"""Reverse projection tests at a bank with 58 available destinations for 60 tokens."""
from functools import lru_cache
from itertools import combinations, product
from math import comb

from numbered_charge_projections_from_graph_tensions import Tension
from crossed_charge_graphs_with_separate_token_pools import bit


def evaluate(rows, slots):
    """Exact signed moment of a separable function on an ordered token list."""
    @lru_cache(None)
    def value(order):
        n = len(order)
        if not n:
            return 1
        offset = n*(n-1)//2
        total = 0
        for mask in range(1, 1 << n):
            keep = []
            coeff = 1
            for j, index in enumerate(order):
                if mask >> j & 1:
                    coeff *= rows[index][slots[offset+j]]
                else:
                    keep.append(index)
            if coeff:
                total += (-1 if mask.bit_count() % 2 == 0 else 1)*coeff*value(tuple(keep))
        return total
    return value(tuple(range(len(rows))))


def controls(sign, q):
    p = Tension(((0, 1), (0, 2), (1, 2)), True, sign, 741+sign)
    goal = (59, 58, 62, 58, 60, 60, 60) if q == 3 else (62, 58, 58, 62, 59, 59, 61)
    bits = [0]*p.n
    for count, pool in zip(goal, p.pools, strict=True):
        for i in pool[:count]:
            bits[i] = 1
    trial = 1-sign
    values = p.controls(trial, bits, field_only=q)
    assert all(sum(bit(values, v) for v in seq) % q == 0 for field, seq, _ in p.packets if field == q)
    repeated = abs(p.mask[p.pools[1][0]])
    assert sum(abs(v) == repeated for field, seq, _ in p.packets if field == 5 for v in seq) == 2
    pool = p.pools[1]
    dest = [i for i, name in enumerate(pool) if bit(values, p.mask[name])]
    assert dest == list(range(58))
    ordinary = p.controls(sign, p.honest())
    start = p.start
    # Only the SAT rows are used from this call. Use an honest control to
    # satisfy the printer's assertion and then test new bits on the same rows.
    seq = list(p.banks(pool, 1, start, ordinary))
    rows = set(seq)
    step = 2*len(pool)-2

    def label(i, d):
        return start+i*step+d
    for i in range(60):
        for j in range(len(pool)):
            assert (-label(i, j), p.mask[pool[j]], 3) in rows
    for a, b in combinations(range(60), 2):
        for j in range(len(pool)):
            assert (-label(a, j), -label(b, j), 3) in rows
    return p, pool, dest, rows, label


def checks(sign, q):
    p, pool, dest, rows, label = controls(sign, q)
    for j in range(5):
        assert (-label(2*j, 2*j), -label(2*j+1, 2*j), 3) in rows
    for j in range(5):
        assert (-label(2*j, 0), -label(2*j+1, 0), 3) in rows
    weights = [[((i+7)*(j+5)+i*i+3*j*j) % 17-8 for j in range(len(pool))] for i in range(10)]
    z = evaluate(weights, dest)
    for i in range(10):
        drop = weights[:i]+weights[i+1:]
        assert evaluate(weights[:i]+[[1]*len(pool)]+weights[i+1:], dest) == evaluate(drop, dest)
    frozen = tuple(range(6))
    # Three genuine exclusion records (1,0,0) on different pairs.
    freeze = {label(i, j): int(frozen[i] == j) for i in frozen for j in range(len(pool))}
    freeze[3] = 0
    for i in range(0, 6, 2):
        scope = (label(i, i), label(i+1, i), 3)
        assert (-scope[0], -scope[1], scope[2]) in rows
        assert tuple(freeze[v] for v in scope) == (1, 0, 0)
    available = dest[len(frozen):]
    assert len(available) == 52
    assert evaluate([[int(i != j) for j in range(len(pool))] for i in range(6)], available) == 1
    print("sign, prime, bank clauses, degree ten, fresh destinations",
          sign, q, len(rows), z, len(available))


def reduced_test(order, marker, projected, q, size):
    # Independent triangle generator solutions. Only the site signs are read from order.
    c = order.count
    assert c in (3, 7) and size in (15, 60)
    main = marker+order.sign
    basis = projected[q]
    if c == 3:
        rhs = ([(i-main, -i, i) for i in range(3)] if q == 3 else [(-main, 0, 0)])
    elif q == 3:
        rhs = [(-main, i, -i, i, 0, 0, 0) for i in range(3)]
    else:
        rhs = [(i+j+k-main, i, j, k, -2*i, -2*j, -2*k) for i, j, k in product(range(5), repeat=3)]
    assert q**(c-len(basis)) == len(rhs)
    # Lift every residual choice, then an explicit spanning tree of individual swaps.
    low = size-2

    def check(x):
        ctrl = order.controls(marker, x, field_only=q)
        for row in basis:
            value = sum(a*ctrl[(t[0]+1)//2] if t else a for t, a in row.items())
            assert value % q == 0
        return ctrl, sum(sum(bit(ctrl, x) for x in seq) % field != 0 for field, seq, _ in order.packets if field != q)
    nswap = 0
    disrupted = 0
    for m, r in enumerate(rhs):
        x = [0]*order.n
        for g, b in zip(order.pools, r, strict=True):
            v = low+(b-low) % q
            assert low <= v <= size+2 and len(g)-v >= low
            for j in g[:v]:
                x[j] = 1
        ctrl, defects = check(x)
        disrupted += defects
        if m:
            continue
        for pool in order.pools:
            one = [j for j in pool if x[j]]
            zero = [j for j in pool if not x[j]]
            for j, k in [(j, zero[0]) for j in one]+[(one[0], k) for k in zero[1:]]:
                assert (x[j], x[k]) == (1, 0)
                # A false extra constraint fixing this printed bit fails on the exchange.
                bad = 2*abs(order.mask[j])-1
                x[j], x[k] = 0, 1
                alternative, _ = check(x)
                assert ctrl[(bad+1)//2] != alternative[(bad+1)//2]
                x[j], x[k] = 1, 0
                nswap += 1
    assert nswap == order.n-c
    return len(basis), len(rhs), nswap, disrupted


def projection(instance, size):
    for mark in range(2):
        fields = instance.numbered(mark, {})
        result = [reduced_test(instance, mark, fields, q, size) for q in (3, 5)]
        print("numbered", instance.n, instance.sign, mark, result)


def exact_costs():
    volume = [1]
    for j in range(1, 11):
        volume.append(sum(comb(j, h)*volume[j-h] for h in range(1, j+1)))
    slots = list(range(58))
    # The five reads ask about destination zero at five disjoint pairs of tokens.
    avoid = [[int(i != 0) for i in slots] for _ in range(10)]
    f = evaluate(avoid, slots)
    assert f == -9 and f % 3 == 0 and f % 5 == 1
    print("ten-token support / five records avoiding zero", volume[-1], f)


if __name__ == "__main__":
    exact_costs()
    for sign in range(2):
        for q in (3, 5):
            checks(sign, q)
        p = Tension(((0, 1), (0, 2), (1, 2)), True, sign, 741+sign)
        projection(p, 60)
