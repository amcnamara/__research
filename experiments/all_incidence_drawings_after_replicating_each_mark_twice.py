"""Every labelled incidence drawing after mixing, up to permuting vertices."""
from collections import defaultdict
from functools import reduce
from operator import and_,xor
from choosing_both_marks_after_conditioning_on_a_tight_cut import totals
from listing_dense_vertex_rows_by_packing_public_columns import solver,sum_at
from collections import Counter
from itertools import combinations
from listing_dense_vertex_rows_by_packing_public_columns import (
    basis,bits,differences,low_trace,residual)
from choosing_both_marks_after_conditioning_on_a_tight_cut import prepare
from regular_choices_with_all_matching_edges_live import blow,menus
from separating_the_marked_vertices_inside_a_dense_matching_test import (
    four,prism,shear)


def drawings(M):
    D=differences(M)
    n=len(basis(D))-1
    d=2*len(D)//n
    W=low_trace(D,require_stars=False)
    assert all(x.bit_count()==d for x in W)
    adj=[sum(1<<i for i,w in enumerate(W) if w>>j&1) for j in range(len(D))]
    def extend(yes,maybe):
        if yes.bit_count()>n or (yes|maybe).bit_count()<n:
            return
        for J in adj:
            k=2-(J&yes).bit_count()
            S=J&maybe
            if k<0 or k>S.bit_count():
                return
            if k==0:
                maybe&=~S
            elif k==S.bit_count():
                yes|=S
                maybe&=~S
        if not maybe:
            if yes.bit_count()==n:
                T=[W[i] for i in bits(yes)]
                if len(basis(T))==n-1:
                    a,b=residual(D,T)
                    yield tuple(sorted((a,b,a^b))),T
            return
        i=maybe&-maybe
        yield from extend(yes|i,maybe^i)
        yield from extend(yes,maybe^i)
    return D,W,list(extend(0,(1<<len(W))-1))


def graph(M,y,D,R):
    image=[sum(((v>>j)&1)<<i for i,v in enumerate(R)) for j in range(len(D))]
    inc=dict(zip(D,image))
    assert all(v.bit_count()==2 for v in image)
    anchor=reduce(xor,map(min,M),y)
    demand=sum_at(image,solver(D)[0](anchor))
    B=defaultdict(list)
    for i,T in enumerate(M):
        zero=min(T)
        t=reduce(and_,(inc[zero^x] for x in T if x!=zero))
        assert t.bit_count()==1
        demand^=t
        for x in sorted(T):
            v=t if x==zero else t^inc[x^zero]
            assert v.bit_count()==1
            B[v].append((i,x))
    n=len(M)
    E=[]
    for v,((u,a),(w,b)) in B.items():
        if demand&v:
            demand^=v
            E.extend(((u,n,a,0),(w,n,b,0)))
            n+=1
        else:
            E.append((u,w,a,b))
    assert demand==0
    return n,E


def test(g):
    n,E=g()
    N,F,_=blow(n,E,[2]*len(E))
    L,shift,known=shear(menus(N,F),37)
    P=[set(T) for T in L]
    D,W,Z=drawings(P)
    K=Counter(a for a,_ in Z)
    print("drawings",g.__name__,len(D),len(W),len(Z),len(K),
          sorted(Counter(len(basis(list(a)+known)) for a in K).items()),flush=True)
    for a,b,_ in K:
        out,log=prepare(P,shift(3),a,b)
        assert out is None and log[-1][1] is None
    C=Counter()
    attempts=0
    for _,T in Z:
        for y in range(4):
            k,R=graph(P,shift(y),D,T)
            out,log=totals(k,R)
            assert out is None
            attempts+=log[0]
            C[k-N]+=1
    print("all two cuts",sum(C.values()),attempts,sorted(C.items()),flush=True)


if __name__=="__main__":
    for g in (four,prism):
        test(g)
