"""Full rows, quadratic labels and bisections with one allowed loss."""

from collections import Counter
from itertools import combinations
from random import Random

from one_rank_dimension_on_graphic_parity_names import (
    columns, labels, projection, rank, union, price, factors, raw, paths,
    graphic, via_line, pair_lift, pair_cut,
)
from check_parity_parts_on_a_ring_of_triangles import closure,value,emit,observe,pair
from obtaining_exact_parity_parts_at_one_lost_dimension import fan,recover


def setup(n,edges,width=None,offset=2,flip=True):
    x,p,q=[1<<(offset+j) for j in range(3)]
    fresh=offset+3
    pools=[[] for i in range(n)]
    for i,j in edges:
        u=1<<fresh;fresh+=1
        pools[i].append((u,0))
        pools[j].append((u,int(flip)))
    G=[]
    for j,U in enumerate(pools):
        if width is not None:
            assert len(U)<=width[j]
            while len(U)<width[j]:
                U.append((1<<fresh,0));fresh+=1
        chain=[(p,0)]+U+[(q,0)]
        for (a,s),(b,t) in zip(chain,chain[1:]):
            assert a!=b
            h=1<<fresh;fresh+=1
            G.extend([(a,1,x,h,s),(h,1,a,b,0),(b,1,h,x,t)])
    H=[z for g in G for z in pair(*g)]
    assert all((S&~x&~b).bit_count()<=1 for S,b in H)
    return fresh,G,H


def examples():
    return [(0,1),(0,1),(2,3),(2,3)],[(0,1),(1,2),(2,3),(0,3)]


def padding(n,E):
    deg=Counter(v for edge in E for v in edge)
    M=max(1,len(E),5*max(deg.values(),default=0))
    width=[M+deg[j] for j in range(n)]
    r,G,H=setup(n,E*6,width)
    return r,G,H,3*M+2


def subsets(P):
    for mask in range(1,1<<len(P)):
        if not mask&1 or mask+1==1<<len(P):
            continue
        yield [[j for i,C in enumerate(P) if (mask>>i)&1==bit for j in C]
               for bit in (0,1)]


def rows_passing(V,L,P,d):
    # One representative modulo the current rows for each even-path syndrome.
    # The first path is set to parity zero.
    hits=set()
    for q in range(1<<(len(P)-1)):
        row=sum(1<<C[0] for j,C in enumerate(P[1:]) if q>>j&1)
        U=[2*v+((row>>j)&1) for j,v in enumerate(V)]
        groups=factors(U)
        if max(len(union(L,C)) for C in groups)<=d:
            hits.add(tuple(sorted(map(tuple,groups))))
    return hits


def choices(V,L,d):
    P=paths(V)
    assert len(factors(V))==1
    W=set()
    for split in subsets(P):
        a,b=price(V,L,split)
        assert b==1
        if a<=d:
            W.add(tuple(sorted(tuple(sorted(C)) for C in split)))
    answer=via_line(V,L,d)
    assert (answer is not None)==bool(W)
    if answer:
        assert tuple(sorted(tuple(sorted(C)) for C in answer)) in W
    assert rows_passing(V,L,P,d)==W
    return len(W)


def print_trial(G,H,n,thresholds,seed):
    N,rows,ids,_=emit(n,H,2,seed)
    ob=observe(N,rows)
    old=ob.lift(0)
    assert not any(value(N,old,r) for r in rows)
    R=sorted(closure(n,ob.H)[0])
    assert len(R)==len(H)
    V,L=columns(n,R)
    assert len(V)==len(G)
    print("print",n,N,len(rows),len(V),rank(V),rank(projection(L)))
    for d,expected in thresholds:
        amount=choices(V,L,d)
        print('certificate count',d,amount)
        assert amount==expected
    return V,L


def main_compare():
    for E,cap,plain in zip(examples(),(16,17),(6,26)):
        n,G,H=setup(4,E)
        V,L=print_trial(G,H,n,[(16,int(cap==16)),(17,1 if cap==16 else 2)],1802)
        assert rank(V)==33 and rank(projection(L))==29
        assert [len(P) for P in paths(V)]==[9]*4
        assert pair_lift(V,L,16) is None
        assert rank(raw.unsplit(n,raw.links(n,H)).basis)==4
        n0,G0,H0=setup(4,E,flip=False)
        assert n==n0 and [labels(g) for g in G]==[labels(g) for g in G0]
        N,rows,ids,_=emit(n,H0,2,1802)
        ob=observe(N,rows)
        assert not any(value(N,ob.lift(0),r) for r in rows)
        A,B=columns(n,sorted(closure(n,ob.H)[0]))
        assert set(map(frozenset,L))==set(map(frozenset,B))
        assert rank(A)==29
        assert graphic(A,B,plain-1) is None
        C=graphic(A,B,plain)
        assert price(A,B,C)==(plain,1)
        print('without offsets',plain,len(C))
        # Complementing any of the active bits must preserve all orders.
        rng=Random(3925)
        for _ in range(32):
            bits=rng.getrandbits(n)
            S=[(s,(v^bits)&s) for s,v in H]
            rng.shuffle(S)
            V,L=columns(n,S)
            assert closure(n,S)[0]==set(S)
            assert not choices(V,L,cap-1) and choices(V,L,cap)
    r,G,H,l=padding(4,[(0,1),(1,2),(2,3)])
    print_trial(G,H,r,[(2+2*l,0),(2+2*l+3,1)],1756)


def graphic_compare():
    for k in (4,5):
        G=fan(k)
        L=[labels(g) for g in G]
        V=projection(L)
        assert pair_lift(V,L,4) is None
        assert bool(pair_cut(L,4))==(k==4)
        decision=graphic(V,L,4)
        assert bool(decision)==(k==4)
    edges=list(combinations(range(5),2))
    counts=Counter()
    for mask in range(1<<len(edges)):
        L=[frozenset(e) for i,e in enumerate(edges) if mask>>i&1]
        V=projection(L)
        for d in range(2,6):
            witness=graphic(V,L,d)
            reference=recover(V,L,d)
            assert (witness is None)==(reference is None)
            if witness is not None:
                width,loss=price(V,L,witness)
                assert width<=d and loss<=1
            counts[reference[1] if reference else 'reject']+=1
    print('graphic comparisons',sum(counts.values()),dict(counts))


def check_graph(n,E):
    m=n//2
    size,G,H,step=padding(n,E)
    V,L=columns(size,H)
    assert rank(V)-rank(projection(L))==len(E)*6
    assert rank(V)==len(G)-n+1
    assert len(paths(V))==n
    cuts=Counter()
    for W in combinations(range(1,n),m-1):
        A={0,*W}
        cuts[sum((i in A)!=(j in A) for i,j in E)]+=1
    for k in range(len(E)+1):
        d=2+m*step+3*k
        assert choices(V,L,d)==sum(c for b,c in cuts.items() if b<=k)
    return len(E)+1


def compare_graphs():
    edges=list(combinations(range(4),2))
    cases=sum(check_graph(4,[e for j,e in enumerate(edges) if mask>>j&1])
              for mask in range(64))
    print("four-vertex thresholds",cases)
    for n in (6,8):
        E=[(i,(i+1)%n) for i in range(n)]
        print('cycle thresholds',n,check_graph(n,E))


if __name__=="__main__":
    graphic_compare()
    compare_graphs()
    main_compare()
