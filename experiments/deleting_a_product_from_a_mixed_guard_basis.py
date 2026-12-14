"""Test the promise on every one-row deletion, separately from witness search.

A set of points is a bit table. Bit j of a table records membership of
the word j. In a row, each token is a monomial mask and 0 is the constant.
"""
from collections import Counter
from itertools import combinations,product

from checking_a_mixed_guard_path_without_translations import (
    binary_charts,permute,testbits)
from closed_public_products_below_the_last_degree import insert,nullspace
from reading_a_quadratic_test_on_mixed_one_guard_equations import (
    factors,product_basis,propose)
from repairing_private_pairs_on_a_common_quadratic_space import add
from transporting_readouts_under_public_affine_retractions import (
    bits,choose,linear_chart,mixed,saturated,terms,units,values)
from readout_frontier import moments


BASE = [{3,5,17},{2,18},{4,12,20},{24},{8,9,12}]
OTHER = [1,2,12,24,31]


def pivots(rows):
    D = {}
    for x in rows:
        insert(D,x)
    return D


def dual(B):
    """Syndromes admitted after each single deletion of a row in B."""
    return [nullspace(pivots(B[:i]+B[i+1:]),len(B))[1][0]
            for i in range(len(B))]


def smaller():
    old = {1}
    for n in range(1,5):
        U = (1<<(1<<n))-1
        old = binary_charts(n,{w | (w&v)<<(1<<(n-1))
                               for w in old for v,_ in testbits(n-1,0)})
        H = [x for x,h in testbits(n,0)]
        P = {p&q for p in H for q in H}
        # At most two products remain when the original rank is at most three.
        assert all((y:=(U^p)&(U^q)) in old or not y for p in P for q in P)
        coords = [sum(1<<x for x in range(1<<n) if x>>i&1) for i in range(n)]
        choices = [{coords[i]&f for f,h in testbits(n,0) if h%(1<<(i+1))==0}
                   for i in range(n)]
        hist = Counter()
        seen = set()
        for T in product(*choices):
            rows = [r for r in T if r]
            if len(rows)<3:
                continue
            span = [0]
            for a in rows:
                span += [w^a for w in span]
            for p in P-set(span):
                family = rows+[p]
                m = len(family)
                S = span+[x^p for x in span]
                key = frozenset(S)
                if key in seen:
                    continue
                seen.add(key)
                good = U
                for x in family:
                    good &= ~x
                if not good:
                    continue
                bad = []
                for b in range(1,1<<m):
                    Z = U
                    for j,w in enumerate(family):
                        Z &= w if b>>j&1 else ~w
                    if (Z|good) not in old:
                        bad.append(b)
                r = len(pivots(bad))
                hist[m,r] += 1
                if r<m:
                    continue
                # Only a whole syndrome basis of bad deletions can defeat all
                # trials. Its dual must itself consist of actual products.
                for B in combinations(bad,m):
                    if len(pivots(B))==m:
                        assert any(S[i] not in P for i in dual(B))
        print("smaller",n,len(old),len(seen),sorted(hist.items()),flush=True)
        if n==4:
            assert len(seen)==65870 and hist[4,4]==168 and not hist[5,5]
    return old


def quotient(n,y,v):
    """Discard one pivot of v after choosing representatives of its orbits."""
    low = v&-v
    z = 0
    for t in bits(y):
        x = t.bit_length()-1
        if x&low:
            x ^= v
        z |= 1<<((x&(low-1))|((x>>1)&-low))
    return z


def geometry(n,y,previous):
    """All legal moves and covering directions, via literal points."""
    moves = 0
    pairs = []
    good = False
    for v in range(1,1<<n):
        singles = y&~permute(lambda x:x^v)(y)
        dropped = [y&m for m,_ in testbits(n,v) if not m&singles]
        moves += len(dropped)
        if any((p&q)==0 for p in dropped for q in dropped):
            pairs.append(v)
            if quotient(n,y,v) in previous:
                good = True
    return good,moves,tuple(pairs)


def census(F,previous):
    G = []
    for b in range(1,32):
        y = sum(1<<x for x in range(32) if values(F,x) in (0,b))
        represented,moves,pairs = geometry(5,y,previous)
        if b in units(5):
            print("deletion",b,hex(y),y.bit_count(),moves,pairs)
        if represented:
            G.append(b)
            j = b.bit_length()-1
            R = [f^F[j] if b>>i&1 else f for i,f in enumerate(F) if i!=j]
            rank = len(pivots(moments(x,terms(5,2)) for x in range(32) if y>>x&1))
            assert rank+len(saturated(5,R))==16
            assert choose(5,R,F[j]^{0},propose)[0]=="verified"
    return G


def trials(F):
    out = []
    for i,f in enumerate(F):
        status,x,_ = choose(5,F[:i]+F[i+1:],f^{0},propose)
        if x is not None:
            assert status=="verified" and not values(F,x)
        out.append(x)
    return out


def five(previous):
    T = [add(BASE,r) for r in OTHER]
    for S in (BASE,T):
        assert [p for p,_ in product_basis(5,S)]==units(5)
    assert all((not values(T,x))==(not values(BASE,x)) for x in range(32))
    y = sum(1<<x for x in range(32) if not values(BASE,x))
    assert y.bit_count()==10 and not geometry(5,y,previous)[0]
    good = census(BASE,previous)
    other = census(T,previous)
    assert good==[1,2,3,4,5,16,17] and other==[3,5,9,17,18,20,24]
    print("good syndromes",good,other,"trials",trials(BASE),trials(T))
    assert trials(T)==[1,0,None,None,0]
    P = [p for p in range(1,32) if factors(5,add(BASE,p)) is not None]
    hist = Counter()
    bad = []
    for B in combinations(P,5):
        if len(pivots(B))<5:
            continue
        k = sum(d in good for d in dual(B))
        hist[k] += 1
        if not k:
            bad.append(B)
    assert bad==[(1,2,4,16,31),tuple(OTHER)]
    print("products",P,"basis counts",sorted(hist.items()),bad)
    # The recovered masks below come from the public equations alone.
    F = mixed(5,BASE,253)
    assert all(factors(5,f) is None for f in F)
    masks = [p for p,_ in product_basis(5,F)]
    rows = [add(F,i) for i in masks]
    actual = trials(rows)
    # Read the hidden chart only to verify what the selector recovered.
    A = linear_chart(5,BASE,253)
    B = [next(i for i in P if add(A,i)==r) for r in rows]
    assert B==[1,24,12,2,31] and actual==[14,None,None,14,15]
    print("public",masks,B,actual)


if __name__=="__main__":
    five(smaller())
