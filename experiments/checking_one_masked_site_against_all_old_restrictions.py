"""Test every allowed old site of the auxiliary reprint in a signed gap.

No true words are given to affine_hints.  The raw seed and chart are
available to the reduction that constructs the auxiliary formula.  The
last two matched scores start from the signed pair check in 9a9e5a73d.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product
from random import Random

from choosing_one_masked_site_on_the_genuine_power_address import (
    arity, bake, bit, impose, locate, parity, reprint,
    signed_score, valid, value,
)
from adding_binary_indicators_before_choosing_the_public_bit import rename


@lru_cache(maxsize=256)
def affine(truth):
    possible = [u for u in range(8) if (truth >> u) & 1]
    result = []
    assert possible
    for mask in range(1, 8):
        values = {parity(mask & u) for u in possible}
        if len(values) == 1:
            result.append((mask, values.pop()))
    return result


def affine_hints(N, clauses):
    """Extract all consequences of complete restrictions of each scope."""
    allowed = defaultdict(lambda: 255)
    for row in clauses:
        w = sorted(row, key=abs)
        key = tuple(map(abs, w))
        allowed[key] &= ~(1 << sum((a < 0) << j for j, a in enumerate(w)))
    basis = {}

    def reduce_row(p):
        while p > 1 and p.bit_length() in basis:
            p ^= basis[p.bit_length()]
        return p

    for names, truth in allowed.items():
        for mask, b in affine(truth):
            p = reduce_row(b + sum(1 << v for j, v in enumerate(names) if mask >> j & 1))
            assert p != 1
            if p:
                basis[p.bit_length()] = p
    return {j: a for j in range(1,N+1) if (a := reduce_row(1 << j)) < 2}


def expected(i, n, F, x):
    if i <= 3 or i >= n + 4 + len(F):
        return 0
    if i < n + 4:
        return bit(x, i-3)
    a, b, _ = F[i-n-4]
    return bit(x,a) | bit(x,b)


def check_sites():
    n = 3
    F = ((1,-2,3),)
    N = arity(n,1)
    rows = range(2 << n)
    fibers = [Counter() for _ in range(N+1)]
    signed = 0
    for masks in product(rows, repeat=3):
        _, G = reprint(n,F,masks)
        hints = affine_hints(N,G)
        cube = [bake(n,F,masks,x) for x in range(8)]
        for x,w in enumerate(cube):
            assert valid(G,w) == valid(F,x)
        assert hints == {i: bit(cube[0],i) for i in range(1,N+1)
                         if all(bit(w,i)==bit(cube[0],i) for w in cube)}
        for i in range(1,N+1):
            a, extra = locate(n,len(F),masks,i)
            q = masks[a]^extra
            fibers[i][q] += 1
            assert impose(n,len(F),masks,i,q) == masks
            # The same two free rows plus any overwritten row give this print.
            altered = tuple(v if j != a else v ^ 15 for j,v in enumerate(masks))
            assert impose(n,len(F),altered,i,q) == masks
            for x,w in enumerate(cube):
                assert bit(w,i) == value(q,x)^expected(i,n,F,x)
                signed += 1
    assert all(h == Counter({q:256 for q in rows}) for h in fibers[1:])
    print("names, signs, preimages per row", N, signed, 256)


def old():
    # A proper old instance; eliminate all other triples on sites 1,2,3
    # then use sites 1,2 to require the last bit.
    F = [tuple((-1)**(v>>i&1)*(i+1) for i in range(3))
         for v in range(8) if v != 1]
    F.append((-1,2,4))
    assert [x for x in range(16) if valid(F,x)] == [9]
    return tuple(F)


def choose(N,G):
    d = affine_hints(N,G)
    return min(d.items()) if d else None


def signs():
    F = old()
    n, x = 4, 9
    N = arity(n,len(F))
    rows = range(2 << n)
    names = range(1,N+1)
    forced_count, spent, seen = Counter(), Counter(), Counter()
    rng = Random(1234)
    for masks in product(rows,repeat=3):
        _,G = reprint(n,F,masks)
        w = bake(n,F,masks,x)
        assert valid(G,w)
        signs1 = Counter(l for clause in G for l in clause)
        assert all(signs1[i]==signs1[-i] for i in names)
        hints = affine_hints(N,G)
        public = {}
        for i in names:
            a, extra = locate(n,len(F),masks,i)
            q = masks[a]^extra
            if 4 <= i <= n + 3:
                q ^= 1 << (i-3)
            if q >> 1 == 0 and not n + 3 < i < n + 4 + len(F):
                public[i] = q & 1
        assert hints == public
        if rng.randrange(64)==0:
            pi, G1 = rename(N,G,rng)
            assert affine_hints(N,G1) == {abs(pi[i]): int(pi[i]<0)^b
                                         for i,b in hints.items()}
            seen["renamed"] += 1
        forced_count.update(hints.keys())
        if hints:
            i,b = min(hints.items())
            assert b == bit(w,i)
            a,extra = locate(n,len(F),masks,i)
            q = masks[a]^extra
            # True gap after conditioning on the independently uniform q.
            spent[i] += (-1)**(b^value(q,x))
        seen[bool(hints)] += 1
    assert all(h == 0 or h == 2048 for h in forced_count.values())
    assert sum(map(abs,spent.values())) == seen[True]
    assert sum(h for i,h in forced_count.items() if n+3<i<n+4+len(F)) == 0
    print("orders, hit seeds, declined", seen["renamed"], seen[True], seen[False])
    print("contributions by chosen name", sorted(spent.items()))
    # Verify first measured row interface and the exact GL orientation.
    for i in (1,2,3,5,7,10,16,22,N):
        for q in rows:
            for b in range(2):
                frozen = (0,30,14)
                masks = impose(n,len(F),frozen,i,q)
                w = bake(n,F,masks,x)
                s = signed_score(n,F,i,frozen,q,b,choose)
                chosen = choose(*reprint(n,F,masks)) == (i,bit(w,i))
                assert s == (-1)**(b ^ bit(w,i)) * int(chosen)
    print("first name signal", Fr(spent[1],32**3))


def admissible_choices():
    # The first row of the last test in 9a9e5a73d was 6 or 12.
    # Choose information visible without an old assignment on this example.
    from charging_an_affine_bucket_on_the_genuine_signed_pair import source_for
    F = old()
    for q,b in ((6,1),(12,0)):
        rows = (q,13,27)
        parts = reprint(4,F,rows)
        _,_,z,_ = source_for(q,b,9)
        # All old signs are available to the reduction here. The response
        # is emitted only on rows that are constant on the old witnesses.
        # This deliberately expensive finite comparator resolves the four
        # payload bits first and checks the selected bit on each reprint.
        def enumerator(N,G):
            found = []
            for x in range(16):
                y = bake(4,F,rows,x)
                if valid(G,y):
                    found.append(bit(y,1))
            return (1,found[0]) if len(set(found))==1 else None
        assert enumerator(*parts) == (1,b)
        scores = [signed_score(4,F,1,rows,q,u&1,enumerator) for u in range(32)]
        assert scores[z] == 1 and sum(scores)==0
        hints = affine_hints(*parts)
        assert hints == ({} if q == 6 else {18:1, 19:1, 20:1})
        print("calibration", q, z, hints, "full score", scores[z], "synthetic", sum(scores)/32)


if __name__ == "__main__":
    check_sites()
    signs()
    admissible_choices()
