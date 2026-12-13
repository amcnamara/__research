"""The first false leaves, the capped search, and the ordinary closure comparison."""

from itertools import combinations
from random import Random

from surviving_public_selector_monomials import (
    apply, avoid, forbid, macaulay, matrices, models, public_models)


# Pairs (scope, forbidden pattern), from the first nonflat false control.
FALSE = ((37,37),(13,1),(13,8),(11,3),(11,2),(26,18),(13,4),(7,7),
         (56,48),(35,0),(13,12),(22,0),(28,12),(56,32),(22,18),(26,10),
         (11,10),(11,9),(52,36),(50,16),(38,0),(22,2),(42,32),(19,1))


def close(n,eqs,d,budget):
    """Largest common invariant subspace of normalized border evaluations.

    Work in the primal, taking the quotient by all commutators,
    idempotence failures and input residuals and their images.
    """
    rows = macaulay(n,eqs,d)
    base = avoid(n,rows,budget)
    if not base:
        return 0
    ops = matrices(n,rows,base)
    work = []
    for a,b in combinations(ops,2):
        work.extend(apply(a,y)^apply(b,x) for x,y in zip(a,b,strict=True))
    for a in ops:
        work.extend(apply(a,x)^x for x in a)
    for eq in eqs:
        value = 0
        for u in eq:
            x = 1
            for i,a in enumerate(ops):
                if u>>i&1:
                    x = apply(a,x)
            value ^= x
        work.append(value)
    pivot = {}
    while work:
        x = work.pop()
        while x:
            j = x.bit_length()-1
            if j not in pivot:
                pivot[j] = x
                work.extend(apply(a,x) for a in ops)
                break
            x ^= pivot[j]
    return len(base)-len(pivot)


def first():
    for d in (2,3):
        st = {}
        eqs = [{3},{6,4}]
        found = models(3,eqs,d,6,st)
        assert found==[0,1,2,6]
        assert st["base"]==7-d and st["commute"]==(d==3)
        assert close(3,eqs,d,6)==len(found)
        print("path",d,st)
    eqs = [forbid(x,s^x) for s,x in FALSE]
    st = {}
    assert not any(all(x&s!=a for s,a in FALSE) for x in range(64))
    assert models(6,eqs,3,64,st)==[]
    assert st["untested"]==[5,16,17,21,31,37,48,49,53,63]
    assert not st["commute"] and st["base"]==12 and st["top"]==1
    assert close(6,eqs,3,64)==0
    print("false",st)


def growing():
    # A signed overlap per triple. Two different triples cannot both be live.
    for k in (1,2,4,8,16):
        n = 3*k
        rows = [row for i in range(1,n+1,3) for row in ((-i,-i-1),(i+1,-i-2))]
        rows.extend((-i-1,-j-1) for i,j in combinations(range(n),2) if i//3!=j//3)
        st = {}
        status,words = public_models(n,rows,2,4*k+1,st)
        expected = {0}|{u<<(3*j) for j in range(k) for u in (1,2,6)}
        assert status=="verified" and set(words)==expected
        assert (st["base"],st["top"],st["commute"])==(4*k+1,k,False)
        assert public_models(n,rows,2,4*k,{})==("outside",[])
        assert close(n,[{(1<<i)|(1<<j)} for i,j in combinations(range(n),2)
                        if i//3!=j//3]+[f for i in range(0,n,3)
                            for f in ({3<<i},{6<<i,4<<i})],2,4*k+1)==len(words)
        print("overlap n, candidates, actual, width",n,st["base"],len(words),max(st["widths"]))


def census():
    rng = Random(18)
    count = extra = nc = 0
    for n in range(2,9):
        for trial in range(120):
            d = rng.randrange(1,n+1)
            eqs = [{sum(1<<k for k in rng.sample(range(n),rng.randint(0,d))) for _ in range(5)}
                   for _ in range(rng.randrange(4*n))]
            st = {}
            found = models(n,eqs,d,1<<n,st)
            expected = [x for x in range(1<<n) if all(
                sum(v&x==v for v in f)%2==0 for f in eqs)]
            assert found==expected
            assert close(n,eqs,d,1<<n)==len(found)
            count += 1
            extra += len(st.get("untested",[]))-len(found)
            nc += not st.get("commute",True)
    print("systems, extra leaves, noncommuting",count,extra,nc)


if __name__=="__main__":
    first()
    growing()
    census()
