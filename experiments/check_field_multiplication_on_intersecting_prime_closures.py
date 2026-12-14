"""Finite conditional maps from the two-edge print, including zero signed entries."""
from collections import Counter
from itertools import product
from math import prod

from check_all_joint_pins_and_the_cost_of_one_common_signed_table import (
    closure, pack, sign, table)
from check_signed_joint_pins_on_five_parallel_planes import weights

C = sorted((i for i in range(32) if closure(i)[1] == i), key=int.bit_count)
VIEW = [pack([7]*5, i) for i in range(32)]
EDGES = (7, 28)


def law(q):
    # Domain includes every legal word, including entries of weight zero.
    legal = {}
    for i in C:
        words = [w for w in product(*(range(7) if i >> j & 1 else (0,) for j in range(5)))
                 if (i & 7 != 7 or w[:3] in q) and (i & 28 != 28 or w[2:] in q)]
        legal[i] = {pack(w, i): w for w in words}
    assert len(legal[31]) == 8575
    # K[a,u] from any legal assignment on a. Never divide by the mass of a.
    K = {}
    for u in C:
        for a in C:
            if a & u != a:
                continue
            dist = K[a,u] = {}
            check = Counter()
            counts = Counter()
            for x, w in legal[u].items():
                m = prod(sign(w[i]) for i in range(5) if (u ^ a) >> i & 1)
                for e, t in zip(EDGES, (w[:3], w[2:])):
                    if u & e == e and a & e != e:
                        m *= q[t]*prod(map(sign, t))
                dist[x] = m
                check[x & VIEW[a]] += m
                counts[x & VIEW[a]] += 1
            assert check.keys() == legal[a].keys()
            assert set(check.values()) == {1} and len(set(counts.values())) == 1
    return legal, K


def all_maps(legal, K):
    trials = zeros = 0
    for u in C:
        small = [a for a in C if a & u == a]
        for a, b in product(small, repeat=2):
            meet = a & b
            assert meet in C
            # Every projected point column of E_a lift_b. Equality of supports
            # is checked too, including all pairs with a common intersection.
            values = Counter()
            counts = Counter()
            for x, m in K[a,u].items():
                key = x & VIEW[a | b]
                values[key] += m
                counts[key] += 1
            assert len(values)*len(legal[meet]) == len(legal[a])*len(legal[b])
            for x, mass in values.items():
                assert mass == K[meet,b][x & VIEW[b]]
                assert counts[x]*len(legal[b])*len(legal[a]) == len(legal[meet])*len(legal[u])
                zeros += int(K[0,a][x & VIEW[a]] == 0)
                trials += 1
    print("commuting kernels", trials, "conditioning on zero signed mass", zeros)
    return zeros


def reduce_point(legal, K, base, t, x):
    """Decompose one point on t with the positive pin at base fixed."""
    assert t & base == base and x in legal[t]
    comps = {}
    for v in C:
        if v & t != v or base & v != base:
            continue
        f = {}
        for y in legal[v]:
            if y & VIEW[base] != x & VIEW[base]:
                continue
            a = K[v,t][x] if x & VIEW[v] == y else 0
            for z, old in comps.items():
                if z & v == z:
                    a -= old.get(y & VIEW[z], 0)
            if a:
                f[y] = a
        comps[v] = f
    assert comps
    return comps


def product_check(legal, K):
    # Base edge fixed at a zero of the signed law. The other edge still has
    # 35 possibilities. Choose u outside the pinned groups.
    root = pack((0,3,6,0,0), 7)
    assert K[0,7][root] == 0
    base = 7
    live = [x for x in legal[31] if x & VIEW[base] == root]
    assert len(live) == 35
    axis = 3
    bit = lambda x: int((x >> (3*axis)) & 7 == 2)
    images = {x:reduce_point(legal,K,base,31,x) for x in live}
    # A nontrivial partition of unity derived as a sum over all allowed
    # records. Every point vector decomposes before and after multiplication.
    assert any(K[base,31][x] == 0 for x in live)
    assert sum(K[base,31][x] for x in live) == 1
    for x in live:
        for y in live:
            assert sum(f.get(y & VIEW[z],0) for z,f in images[x].items()) == int(x == y)
    for field in (2, 3, 5, 13, 29):
        # Sum of the point records minus the constant, times one variable.
        for mult in (lambda x: 1, bit):
            mass = sum(mult(x)*K[base,31][x] for x in live)
            assert sum(mult(x)*images[x][base].get(root,0) for x in live) == mass
            for y in live:
                got = sum(mult(x)*images[x][31].get(y,0) for x in live)
                assert (got - mult(y) + mass) % field == 0
    print("zero-edge pin", len(live), "extension weights", Counter(K[base,31][x] for x in live))


def scalar_failure(q):
    # A single signed functional, unlike the conditional vector, loses
    # information on a derived expression. The expression is not an axiom.
    assert q[0,0,1] == 1 and q[0,0,0] == -1
    total = q[0,0,1]+q[0,0,0]
    assert total == 0 and q[0,0,1] == 1
    print("one scalar before, after", total, q[0,0,1])


def incidence():
    # A genuine private site beyond two closed sets on which the earlier
    # single-set estimate on the intersection alone is insufficient.
    for a, b in product(C, repeat=2):
        extra = [e for e in EDGES if a & e != e and b & e != e]
        if not extra:
            continue
        v = 0
        for e in extra:
            v |= e
        x = v & ~a
        y = v & ~b
        assert min(x.bit_count(),y.bit_count())*2 > 3*len(extra)
        assert any((x & y) >> j & 1 and sum(e >> j & 1 for e in extra) == 1 for j in range(5))
        if 2*(x & y).bit_count() <= 3*len(extra):
            print("two fresh sets",a,b,x,y)
            return
    raise AssertionError


if __name__ == "__main__":
    assert len(C) == 9
    incidence()
    q = table()
    scalar_failure(q)
    assert all_maps(*law(q)) == 0
    mixed = law(weights(7))
    assert all_maps(*mixed) > 0
    product_check(*mixed)
