"""Line and assignment checks, including the original mixed equation reader."""
from collections import Counter
from itertools import combinations
from random import Random

from check_bisections_of_path_products_on_mixed_equations import (
    columns, pair, closure, emit, value, observe, price, projection,
    rank, pair_lift, setup, examples, paths, subsets,
)
from exact_parity_parts_by_repeated_row_lifts import factors, union, raw
from ordering_parity_parts_by_the_rank_of_the_affine_terms import (
    lines, recognize, charge, public, split,
)
from check_single_affine_parity_order_on_measured_lists import bridge, triangles
from choosing_signed_conjunctions_to_cover_the_measured_parities import (
    PairClasses, public as solve,
)
from obtaining_exact_parity_parts_at_one_lost_dimension import recover as earlier
from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
from check_horn_deletions_that_change_under_identical_mixed_rows import masks


def squares(m,detours=0):
    x,h,k=4,8,16
    q=[1<<(5+j) for j in range(2*m)]
    n=5+2*m
    G=[]
    for j,u in enumerate(q):
        v=q[(j+1)%(2*m)]
        a=(h,k)[j%2]
        G.extend([(x,1,u,v,0),(u,1,x,a,0),(a,1,u,v,1),(v,1,a,x,0)])
        for b in (x,a):
            for _ in range(detours):
                t=1<<n
                n+=1
                G.extend([(b,1,u,t,0),(b,1,v,t,0)])
    return n,G,[w for g in G for w in pair(*g)]


def ordered(G,n):
    return [raw.multiply(n,2*i+1-b,2*(u|v)+e) for i,b,u,v,e in G],[{i|u,i|v} for i,b,u,v,e in G]


def sum_vectors(V,C):
    z=0
    for i in C:z^=V[i]
    return z


def exhaustive(V,L,d):
    n=len(V)
    masks=(1<<n)-1
    U=raw.Span(V)
    # Use all relations explicitly on this small example.
    deps=[0]
    for x in U.null:
        deps += [w^x for w in deps]
    costs={}
    for q in range(1,masks,2):
        r=masks^q
        if sum(w&q==w for w in deps)*sum(w&r==w for w in deps)*2!=len(deps):
            continue
        A=list(raw.bits(q));B=list(raw.bits(r))
        w=max(len(union(L,C)) for C in [A,B])
        if w>d:continue
        z=next(x for t in deps if (x:=sum_vectors(V,raw.bits(t&q))))
        conn=len(factors([V[j] for j in A]))==len(factors([V[j] for j in B]))==1
        costs[q]=(w,z,conn)
    return costs


def small_projections(V,L):
    """Every nonzero full line projecting to at most two names."""
    names=sorted(union(L,range(len(V))))
    ix={a:1<<i for i,a in enumerate(names)}
    J=raw.Span([sum(ix[i] for i in T) for T in L])
    def lift(v):
        return sum_vectors(V,raw.bits(v))
    K=raw.Span(map(lift,J.null))
    D=[0]
    for x in K.basis:
        D.extend([x^b for b in D])
    for A in [(),*combinations(names,2)]:
        w=sum(ix[i] for i in A)
        if not J.residue(w):
            z=lift(J.solve(w))
            for b in D:
                if z^b:
                    yield z^b,set(A)


def accepted(V,L,d,trials):
    M=projection(L)
    r=charge(V,L)
    log={'trials':0,'maxfixed':0}
    passed={}
    n=0
    for z,D in trials:
        n+=1
        sol=split(V,L,M,r,d,z,D,log)
        if sol:
            assert price(V,L,sol)[0]<=d and price(V,L,sol)[1]==1
            passed[z]=D
    return n,passed


def check_squares():
    n,G,H=squares(2)
    assert closure(n,H)[0]==set(H)
    V,L=ordered(G,n)
    assert rank(V)==13 and charge(V,L)==2 and len(factors(V))==1
    a=exhaustive(V,L,12)
    P=dict(lines(V,L))
    Q=dict(lines(V,L,False))
    low=[z for w,z,c in a.values() if w<=8]
    assert len(low)==4 and min(w for w,z,c in a.values())==8
    assert all(z not in Q and len(P[z])==4 for z in low)
    assert all(z in P for w,z,c in a.values() if c)
    assert any(z not in P for w,z,c in a.values() if not c)
    assert pair_lift(V,L,8) and not recognize(V,L,7)
    print('four squares, 32767 splits',Counter((w,c,z in P) for w,z,c in a.values()))
    for m in (2,3,4,7):
        n,G,H=squares(m)
        V,L=ordered(G,n)
        parts=[list(i for i in range(len(G)) if i//4%2==b) for b in (0,1)]
        assert rank(V)==6*m+1 and charge(V,L)==2
        assert price(V,L,parts)==(4*m,1)
        assert all(len(factors([V[i] for i in A]))==1 for A in parts)
        z=sum_vectors(V,range(0,len(G),8))
        assert z==sum_vectors(V,range(4,len(G),8))
        assert len(dict(lines(V,L))[z])==2*m
        print('alternating',m,len(G),rank(V),'shared',2*m)


def detour_control(V,L,d):
    assert pair_lift(V,L,d)
    U=sorted(zip(V,L),key=lambda item:sorted(item[1]))
    Random(9).shuffle(U)
    V,L=map(list,zip(*U))
    log={}
    assert rank(V)==21 and charge(V,L)==2
    assert not pair_lift(V,L,d)
    assert not recognize(V,L,d-1)
    assert price(V,L,recognize(V,L,d,log))==(d,1)
    assert (log['width'],log['fixed'],log['exceptional'])==(4,2,2)
    assert accepted(V,L,d,small_projections(V,L))==(763,{})
    assert accepted(V,L,d,lines(V,L,False))==(21,{})
    count,hits=accepted(V,L,d,lines(V,L))
    assert count==39 and len(hits)==1 and len(next(iter(hits.values())))==4
    print('detours',count,'lines, one success',log)


def compared_paths():
    # For four paths the contributions to loss are #split + #bins
    # containing whole paths minus one. Here each single path has no
    # more labels than the other three together. A split cannot improve
    # on the best bipartition of whole paths.
    tally=Counter()
    for T in range(64):
        E=[e for t,e in enumerate(combinations(range(4),2)) if T>>t&1]
        n,G,H=setup(4,E)
        V,L=ordered(G,n)
        P=paths(V)
        assert all(len(union(L,C))<=len(union(L,[j for A in P if A!=C for j in A]))
                   for C in P)
        d=min(price(V,L,K)[0] for K in subsets(P))
        log={}
        assert price(V,L,recognize(V,L,d,log))==(d,1)
        assert recognize(V,L,d-1) is None
        tally[log['route']]+=1
    print('four-path thresholds',dict(tally))


def sparse(seed=7219):
    rng=Random(seed)
    stats=Counter()
    for _ in range(1600):
        n=rng.randrange(4,10)
        edges=list(combinations(range(n),2))
        L=[set(e) for e in rng.sample(edges,rng.randrange(n,min(len(edges)+1,n+8)))]
        k=rng.randint(1,4)
        V=[(v<<k)+rng.getrandbits(k) for v in projection(L)]
        for d in (n//2+1,n-1):
            log={}
            got=recognize(V,L,d,log)
            expected=earlier(V,L,d)
            assert (got is None)==(expected is None)
            if got:
                w,t=price(V,L,got)
                assert w<=d and t<=1
            stats[log['route']]+=1
    print('random comparison',sum(stats.values()),dict(stats))


def dense():
    G=[(x,1,u,v,e) for x in (1,2) for u,v,e in ((4,8,0),(8,16,0),(4,16,1))]
    H=[t for g in G for t in pair(*g)]
    N,rows,_=hidden(5,masks(5,H),1833)
    assert public(N,rows,2,1) is None
    view,P=public(N,rows,2,2)
    V,L=columns(5,raw.corner_list(view))
    assert price(V,L,P)==(2,0) and charge(V,L)==2
    verdict,out=solve(N,rows)
    assert verdict=='YES' and not raw.values(rows,raw.point(N,out))
    print('dense',N,len(rows),len(P))


def printed(case,d,detour=False):
    n,G,H=case
    N,rows,_,_=emit(n,H,2,1833)
    ob=observe(N,rows)
    H=sorted(closure(n,ob.H)[0])
    assert len(H)==2*len(G)
    V,L=columns(n,H)
    log={}
    got=recognize(V,L,d,log)
    assert got and price(V,L,got)==(d,1)
    assert not recognize(V,L,d-1)
    if detour:
        detour_control(V,L,d)
    j=PairClasses(n,H)
    mark=ob.masks[ob.marker]
    outcomes=[]
    for b in (0,1):
        stats={}
        answer,w=j.solve(f=mark,v=mark*b,log=stats)
        assert stats['trials']==1 and stats['choice']==0
        if answer=='YES':
            out=ob.lift(w)
            assert out[ob.marker]==b
            assert not any(value(N,out,r) for r in rows)
        else:
            assert answer=='NO' and b==1
        outcomes.append(answer)
    print('printed',N,len(rows),d,outcomes,log)


if __name__=='__main__':
    check_squares()
    sparse()
    compared_paths()
    dense()
    printed(squares(2,1),12,True)
    printed(setup(4,[(0,1),(2,3)]),11)
    for E,d in zip(examples(),(16,17)):
        printed(setup(4,E),d)
    printed(triangles(4),6)
    printed(bridge(9,1,1,18),30)
