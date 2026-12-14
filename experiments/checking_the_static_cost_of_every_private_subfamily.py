"""Tiny full-space checks of the simultaneous degree identity.

Truth tables and all subfamilies are used for scoring, never for locating
a public repair. The growing controls call the public solver separately.
"""
from itertools import product
from random import Random

from repairing_private_pairs_on_a_common_quadratic_space import (
    affine, encode, insert, mixed, patterns, read, reduce_pairs, solve, values)


def excess(n,F,charge):
    """Least excess through all degrees, including constants."""
    terms = sorted(range(1<<n),key=int.bit_count)
    order = {v:j for j,v in enumerate(terms)}
    Y = [x for x in terms if not values(F,x)]
    pivots = {}
    defects = []
    for d in range(n+1):
        for t in terms:
            if t.bit_count()==d:
                insert(pivots,sum(int(x&t==t)<<i for i,x in enumerate(Y)))
        defects.append(sum(t.bit_count()<=d for t in terms)-len(pivots))
    pivots = {}
    room = []
    for D in range(n+3):
        for f,c in zip(F,charge):
            for t in terms:
                if c+t.bit_count()==D:
                    mask = 0
                    for x in f:
                        mask ^= 1<<order[x|t]
                    insert(pivots,mask)
        room.append([sum(terms[i].bit_count()<=d for i in pivots) for d in range(n+1)])
    return min(e for e in range(n+3)
               if all(room[min(n+2,d+e)][d]==defects[d] for d in range(n+1)))


def subfamilies(n,R,Q):
    cr = [max(map(int.bit_count,f),default=0) for f in R]
    k = len(Q)
    all_costs = {}
    for b in range(1<<k):
        parts = [q for i,q in enumerate(Q) if b>>i&1]
        all_costs[b] = excess(n,R+parts,cr+[2]*len(parts))
    F = R+[q^{3<<(n+2*i)} for i,q in enumerate(Q)]
    actual = excess(n+2*k,F,cr+[2]*k)
    assert actual==max(all_costs.values())
    return actual,all_costs


def tiny():
    rng = Random(7701)
    sizes = {}
    strict = 0
    for j in range(240):
        def row():
            return {t for t in range(7) if rng.randrange(2)}
        Q = [row(),row()]
        R = [row() for _ in range(j%3)]
        e,c = subfamilies(3,R,Q)
        strict += e>max(c[0],c[3])
        sizes[e] = sizes.get(e,0)+1
    print("all degrees, full private cost, strict middle",sizes,strict)
    assert strict
    # Repeated full-rank quadric.
    assert subfamilies(4,[],[{0,3,12}]*2)[0]==2
    # Odd parity plus pairwise exclusion still has no private plane.
    for flag in (False,True):
        F = [{3},{5},{6}]+([{0,1,2,4}] if flag else [])
        assert not reduce_pairs(3,F)[3]["labels"]
        assert sum(not values(F,x) for x in range(8))==(3 if flag else 4)


def fields():
    # Degree loss on all normalized plane monomials with st equal to z²+z+1.
    tests = 0
    for p in (2,3,5,13):
        for i,j in product(range(p),repeat=2):
            val = [(-sum(pow(s,i,p)*pow(t,j,p)
                         for s,t in product(range(p),repeat=2)
                         if (s*t-z*z-z-1)%p==0))%p for z in range(p)]
            if i==j==0:
                assert val==[1]*p
            for degree in range(i+j+1):
                val = [(b-a)%p for a,b in zip(val,val[1:])]
            assert not any(val)
            tests += 1
    print("normalized prime-field moments",tests)


def common(k,shift):
    Q = {0}|{(1<<j)|(1<<(k+j)) for j in range(k)}
    return [Q^{3<<(2*k+2*i)}^({1<<i} if shift else set()) for i in range(k)]


def growing():
    for k in (3,4,5):
        n = 4*k
        for shift in (False,True):
            F = mixed(n,common(k,shift),37)
            status,x,log = solve(n,F)
            assert status=="verified" and not values(F,x)
            assert len(log["stages"][0]["basis"])==k
            assert affine(n,F)[0]=="outside"
            if k<=4:
                assert patterns(n,F)[0] is None
            print("shared form, positions, distinct tails, word",n,shift,x)
            if k==3:
                for sign in (0,1):
                    rows,_ = encode(n,F,sign,37,preserve=True)
                    status,word,data = read(rows)
                    assert status=="verified"
                    print("raw",sign,len(rows),len(word),data["primary"])


if __name__=="__main__":
    tiny()
    fields()
    growing()
