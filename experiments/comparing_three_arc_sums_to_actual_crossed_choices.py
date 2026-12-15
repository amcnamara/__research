"""Direct sums, gauges, strict cuts and recovered signed requests."""
from collections import Counter
from itertools import combinations

from checking_the_actual_prefixes_on_a_single_alternating_tour import (
    SMALL, B, controls, printed_rows, transformed, force, score, Selector,
    probe, Field, calls, packet, samples, support, span, slots, Random)
from testing_the_sum_of_three_rejoined_ternary_arcs import sum3
from reading_a_ternary_sum_along_a_cycle_of_short_and_long_links import (
    read, linear, manifest)
from reading_a_ternary_arc_when_two_negative_links_cancel import (
    read as compare, cross, crossed)


def check_graph(A,g,h):
    b=crossed(A,g,h)
    n=len(A)//2
    edges=[(j//2,b.index(j)//2) for j in range(len(b))]
    assert all(a!=b for a,b in edges)
    assert len({tuple(sorted(E)) for E in edges})==len(edges)
    cuts=Counter()
    best=Counter()
    for S in range(1<<(n-1)):
        cut={i for i,(u,v) in enumerate(edges) if ((S>>u)^(S>>v))&1}
        if 2<=S.bit_count()<=n-2:
            cuts[len(cut)]+=1
        cost=len(cut^{g,h})
        best[cost]+=1
    assert min(cuts)==6 and min(best)==2
    return best[2]


def zeros(words):
    return {J for J in combinations(range(len(next(iter(words)))),3)
            if all(sum(w[i] for i in J)%3==0 for w in words)}


def strict():
    for A,e,g,h in ((SMALL,0,1,14),(B,3,0,14)):
        P=slots(A)
        W,V=samples(P),support(P)
        bad=zeros(W)
        assert W<=V and not zeros(V)
        assert (len(W),span(W),len(bad),len(V),span(V))==(
            (28,7,4,33,8) if A==SMALL else (60,9,20,483,12))
        if A==SMALL:
            assert bad=={(0,1,14),(0,4,5),(8,11,12),(12,14,15)}
            assert all(any(w[i]!=w[j] for w in W) for i,j in combinations(range(16),2))
        for t in bad:
            # Every missed test has a positive normalized word.
            i,j,k=t
            assert sum3(P,i,j,k,1,r=1) is None
            assert sum3(P,i,j,k,1,r=2)
        assert tuple(sorted((e,g,h))) in bad
        gauges=check_graph(A,g,h)
        assert gauges==(2 if A==SMALL else 1)
        tails=Counter(((x[e]+x[g]+x[h])%3,(x[g]-x[h])%3) for x in V)
        print("profile",len(A)//2,gauges,sorted(tails.items()))
        if A==SMALL:
            assert [tails[1,i] for i in range(3)]==[0,0,1]
            assert sum3(P,0,4,5,1,r=1) is None
        else:
            assert [tails[1,i] for i in range(3)]==[6,12,59]


def rings():
    trials=0
    rng=Random(601)
    for n in range(5,11):
        a,g,h,e=manifest(n)
        P=slots(a)
        assert check_graph(a,g,h)==2
        V=support(P)
        assert span(V)==n-1+int(n%3==0)
        triples=zeros(V)
        assert triples==({tuple(sorted((2*i,2*i+1,(2*i-1)%(2*n))))
                          for i in range(n)} if n%3 else set())
        for J in combinations(range(2*n),3):
            expected=J not in triples
            assert bool(linear(P,Counter(J)))==expected
            trials+=1
        for _ in range(160):
            row={i:rng.randrange(3) for i in range(2*n-1)}
            row[2*n-1]=-sum(row.values())%3
            ok=any(sum(x[j]*a for j,a in row.items())%3 for x in V)
            assert bool(linear(P,row))==ok
            trials+=1
        print("direct",n,len(V),span(V),len(triples))
    print("row checks",trials)


def both(A,g,h,e,seed,strict=False):
    T=cross(A,g,h)
    C,K=transformed(printed_rows(len(T)//3,T),Random(seed))
    j=9*e+3*((1+2*(e%2))%3)+1
    if strict:
        # The frame search must miss on all candidates, not just a supplied pair.
        L=[]
        assert compare(C,K[j],L,backend=lambda *args:sum3(*args,r=1)) is None
        assert len(L)==(2 if A==SMALL else 1)
        assert compare(C,K[j]) is None
    log=[]
    W=read(C,K[j],log)
    print("signed",len(C),K[j],log,flush=True)
    assert W is not None
    if not strict:
        assert bool(W)==(len(A)%3==0)
        assert log[1][0]==("ramp" if W else "constant")
        # The same file still allows a request at the short arc.
        V=read(C,K[4])
        assert V and score(C,V)==0
    if W:
        assert score(C,W)==0
        assert score(force(C,K[j]),W|{len(W)+1:0,len(W)+2:0})==0
    return C,K,W


def run():
    controls()
    strict()
    rings()
    markers=[]
    for seed in (37,38):
        C,K,W=both(SMALL,1,14,0,seed,True)
        V=W|{len(W)+1:0,len(W)+2:0}
        assert [score(force(C,K[j]),V) for j in (1,4,7)]==[1,0,1]
        D=Selector(V,force(C,K[4]),seed-37)
        i=2*len(V)
        assert D.variables[i:i+2]==bytes((38-seed,seed-37))
        probe(Field(D.Q),D)
        markers.append(D.variables[i+1])
        both(B,0,14,3,seed,True)
        for n in (5,6,7,8,9,31,33,127,129):
            both(*manifest(n),seed)
    calls(packet(),markers)


if __name__=="__main__":
    run()
