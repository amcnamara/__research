"""Direct shear failures, and prefix extension on actual mixed equations."""

from itertools import combinations
from unittest.mock import patch

import testing_the_prescribed_classes_of_hidden_binary_products as prior
from hidden_binary_literals_in_a_public_quadratic_span import restore
from lifting_hidden_binary_classes_in_one_pass import (
    acquire, decide, evaluate, flag, lift_blocks, polar_space, prefix_rows,
    preserving, product, read, solver, units,
)
from reading_switch_witnesses_at_the_actual_public_address_rows import Field, Selector, probe


def translated(f,z):
    g = set()
    for v in f:
        a = v&z
        while True:
            g ^= {v^a}
            if not a:
                break
            a = (a-1)&z&v
    return g


def shears():
    for n in (2,3,4,6):
        rows = [{1<<j,(1<<i)|(1<<j)} for i,j in combinations(range(n),2)]
        u = units(n)
        v = u.copy()
        v[0] ^= v[-1]
        for z in range(1<<n):
            eqs = [translated(f,z) for f in rows]
            assert restore(n,eqs,u) is not None
            assert (restore(n,eqs,v) is not None)==(n==2)
            ans = lift_blocks(eqs,[v])
            assert ans is not None and not any(evaluate(f,ans) for f in eqs)
        print("clique, translations, direct failures",n,1<<n,0 if n==2 else 1<<n)


def nested(k):
    return ([(i,-j) for i,j in combinations(range(1,k+1),2)] +
            [(-i-k,-j) for i in range(1,k+1) for j in range(i,k+1)])


def failures(eqs,U):
    """Test all lower coefficients on all present graph edges."""
    n = len(U)
    assert not solver(U)[1]
    pivots = prefix_rows(eqs,U)
    assert len(pivots)==len(eqs)
    terms = []
    for x,y in combinations(units(n),2):
        f = {x|y}
        for p in sorted(pivots,reverse=True):
            if p in f:
                f ^= pivots[p]
        if any(t.bit_count()>1 for t in f):
            continue
        terms.append(bool(f-{x,y,0}) or ((0 in f)!=((x in f) and (y in f))))
    return len(terms),sum(terms)


def growing():
    for k in (3,4,5,6):
        n = 2*k
        eqs = prior.binary_system(n,nested(k),112+k)
        rows,_ = prior.encode(n,eqs,0,114+k)
        count,eqs,_,_,free = acquire(rows)
        assert count==n and not free
        S = polar_space(n,eqs)
        layers,r = flag(n,preserving(n,S))
        assert [list(map(len,L)) for L in layers]==[[1]]*(k-1)+[[2]]+[[1]]*(k-1)
        U = sum(sum(layers,[]),[])
        assert len(S)==len(eqs)==k*k
        # A basis with all the right polar edges, despite a wrong literal lift.
        hit = sum(len(polar_space(n,eqs+[product(x,y)]))==len(S)
                  for x,y in combinations(U,2))
        assert hit==k*k and restore(n,eqs,U) is None
        edges,bad = failures(eqs,U)
        assert edges==hit and bad>0
        state,word,log = read(rows)
        assert state=="verified" and log["radical"]==r
        assert all(any(word[abs(i)]==int(i>0) for i in c) for c in rows)
        print("sites, clauses, layers, polar edges, failed direct",n,len(rows),len(layers),hit,bad)
        if k==6:
            probe(Field(1<<38),Selector(word,rows,0))


def cycle(q):
    return [(-1-2*i-a,-1-2*((i+1)%q)-b)
            for i in range(q) for a in range(2) for b in range(2)]


def comparison():
    for k in (5,7,9,11,13):
        n = 2*k
        eqs = prior.binary_system(n,cycle(k),771+k)
        a,_,log = prior.decide(n,eqs)
        b,_,result = decide(n,eqs)
        assert a==b=="verified"
        assert result["layers"]==[[2]*k]
        print("twin classes, previous saturations, now",k,len(log),1)


if __name__=="__main__":
    shears()
    growing()
    comparison()
    with patch.object(prior,"decide",decide):
        prior.census()
    for sign in (0,1):
        for good in (False,True):
            rows,held = prior.encode(11,prior.attached(good),sign,prior.first_seed(sign))
            status,word,log = read(rows)
            assert status==("verified" if good else "impossible")
            if good:
                assert word[held]==sign
            print("old signed controls",len(rows),status,log)
