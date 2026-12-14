"""Finite checks of the public split, rank bound and arbitrary affine pins."""
from collections import Counter
from itertools import combinations
from random import Random

from acquiring_an_order_before_mixed_affine_readouts import (
    bits,multiply,plane)
from recovering_independent_polar_components_from_mixed_rows import split
from recovering_locally_restricted_guard_spaces_from_public_rows import (
    basis,clusters,decompose,finest,local_words,solve,units,values)
from repairing_private_pairs_on_a_common_quadratic_space import mixed
from pricing_new_affine_links_after_a_guard_is_pinned import pin


def spaces(d):
    for size in range(d+1):
        for piv in combinations(range(d),size):
            rows=[1<<i for i in piv]
            free=[(j,1<<v) for j,i in enumerate(piv) for v in range(i) if v not in piv]
            for mask in range(1<<len(free)):
                a=rows.copy()
                for k,(j,b) in enumerate(free):
                    if mask>>k&1:
                        a[j]^=b
                yield a


def span(B):
    out=[0]
    for b in B:
        out+=[x^b for x in out]
    return out


def signature(parts):
    return {tuple(sorted(span(V))) for V in parts}


def planes():
    E=[x|y for x,y in combinations(units(4),2)]
    Q=[{e for i,e in enumerate(E) if u>>i&1} for u in range(64)]
    simple={i for i,q in enumerate(Q) if plane(q)}
    counts=Counter()
    for A in spaces(6):
        C=basis(x for x in span(A) if x in simple)
        if len(C)!=len(A):
            counts[None]+=1
            continue
        recovered=finest(4,[Q[i] for i in A])
        direct=split(4,[Q[i] for i in C])
        assert signature(recovered)==signature(direct)
        counts[len(direct)]+=1
    assert sum(counts.values())==2825
    print("four-bit split",counts,flush=True)


def price():
    true=[(0,2),(1,3),(4,5)]
    parts=[[e] for e in units(6)]
    counts=Counter()
    for A in spaces(6):
        def rank(groups):
            S=span(A)
            def size(I):
                mask=sum(1<<i for i in I)
                return sum(x&~mask==0 for x in S).bit_length()-1
            return len(A)-sum(map(size,groups))
        old=rank(true)
        # The oracle permits one additional pair. It must accept the true
        # groups and their subsets. A tie can strand both remaining pieces.
        found=clusters(parts,A,2,lambda I:len(I)<=1 or I in true+[(0,1)],[])
        paid=rank(found)
        assert paid<=9*old
        counts[old,paid]+=1
    assert counts[1,2]
    print("six-bit links",sorted(counts.items()),flush=True)


def words():
    rng=Random(6241)
    counts=Counter()
    def subset(L):
        return {u for u in L if rng.randrange(2)}
    for k in range(180):
        # Two isolated parents. The crossing terms cannot be internalized
        # unless one side cancels. Compute actual eligibility in that case.
        n=8
        U=units(5)
        R=[]
        for t in (0,4):
            old=[multiply({u}|subset([0]),subset(U[i+1:]+[0]))
                 for i,u in enumerate(U)]
            P=pin(5,old,rng.randrange(1,32),rng.randrange(2))
            R.extend({x<<t for x in row} for row in P)
        R.append(set(bits(rng.randrange(1,16)|(rng.randrange(1,16)<<4)))|subset([0]))
        R=mixed(n,R,k+1)
        status,x,log=solve(n,R,bound=4,extras=2,draw=rng.getrandbits)
        X=[y for y in range(256) if not values(R,y)]
        assert status!="outside" and (x is None or x in X)
        counts[bool(X),status]+=1
        out=decompose(n,R,bound=4,extras=2)
        if out is None:
            assert status=="empty" and not X
            continue
        cells,tests,lift=out
        offset=0
        targets={0}
        for cell in cells:
            V,F,_,_=cell
            m=(1<<len(V))-1
            actual={sum((((a>>offset)&m&y).bit_count()%2)<<j
                        for j,(a,_) in enumerate(tests))
                    for y in range(m+1) if not values(F,y)}
            offered={a for a,_ in local_words(cell,tests,offset,12,rng.getrandbits)}
            assert offered==actual
            targets={a^b for a in targets for b in actual}
            offset+=len(V)
        z=sum(b<<j for j,(_,b) in enumerate(tests))
        assert (z in targets)==bool(X)
    print("random pinned",counts,flush=True)


if __name__=="__main__":
    planes()
    price()
    words()
