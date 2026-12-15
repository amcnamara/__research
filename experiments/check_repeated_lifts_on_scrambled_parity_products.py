"""Compare both rank budgets on signed mixed rows and all small profiles."""
from collections import Counter
from itertools import product
from random import Random
from exact_parity_parts_by_repeated_row_lifts import (
    price, raw, rank, public, recover, Exact,
    labels, union, coordinates, factors, projection,
)
from obtaining_exact_parity_parts_at_one_lost_dimension import fan, truth
from recovering_a_low_loss_partition_of_parity_products import partition
from checking_recovered_parts_by_enumerating_their_total_loss import costs,corners
from check_parity_parts_on_a_ring_of_triangles import locks,emit,observe,closure,pair,Recovered,value
from checking_two_controls_on_the_mixed_parity_fan import two
from paying_for_one_hidden_site_on_a_long_forced_parity_path import greedy

def gatevec(n,G):
    return [raw.multiply(n,2*i+1-b,2*(u|v)+e) for i,b,u,v,e in G], [labels(g) for g in G]


def check(V,L,d,optimum):
    if optimum:
        assert recover(V,L,d,optimum-1,products=True) is None
    info={}
    parts=recover(V,L,d,optimum,info,products=True)
    assert parts and price(V,L,parts)[1]==optimum
    assert len(info['lifts'])==optimum
    A=V
    # A minimum-price partition loses no local rank at any projected step.
    r=rank(A)
    R=[rank(A[i] for i in C) for C in parts]
    for method,row in info['lifts']:
        T=[(2*v)+((row>>j)&1) for j,v in enumerate(A)]
        r+=1
        assert rank(T)==r
        assert [rank(T[i] for i in C) for C in parts]==R
        for j,support in enumerate(coordinates(T)):
            names=set()
            for i in raw.bits(support):
                names.symmetric_difference_update(L[i])
            assert names==L[j]
        A=T
    assert all(len(union(L,C))<=d for C in factors(A))
    return parts,info


def fans():
    costs_one=[]
    for k in (3,5):
        G=fan(k)
        V=[truth(k+3,g) for g in G]
        L=[labels(g) for g in G]
        hist=costs(G,V,4)
        opt=min(hist)
        check(V,L,4,opt)
        costs_one.append(opt)
        print("fan",k,opt,sorted(hist.items()))
    G=fan(5)+[(i<<8,b,u<<8,v<<8,e) for i,b,u,v,e in fan(3)]
    V,L=gatevec(14,G)
    P=partition(V,9,2)
    assert price(V,L,P.parts)==(7,0)
    groups,info=check(V,L,4,sum(costs_one))
    print("two",price(V,L,groups),info)


def all_signs():
    rng=Random(71123)
    hist=Counter()
    for a in product(range(4),repeat=7):
        G=[(i,t&1,u,v,t>>1) for (i,_,u,v,_),t in zip(fan(3),a)]
        rng.shuffle(G)
        V=[truth(6,g) for g in G]
        L=[labels(g) for g in G]
        m=min(costs(G,V,3))
        p,info=check(V,L,3,m)
        hist[m]+=1
    print('seven sign pairs',sorted(hist.items()))
    assert hist[2] and sum(hist.values())==16384

def challenge():
    A=[0,3,1,4,5,6,2,7]
    # v=1 and w=2, A distances 4/4
    B=[0,1,8,2,9,10,11,12]
    # B distances 2/6, common chord only uv
    return [(1,1,2<<x,2<<y,int(L==B and 0 in (x,y))) for L in [A,B] for x,y in zip(L,L[1:]+L[:1])]


def compare_labels():
    G=challenge()
    H=[c for g in G for c in corners(g)]
    assert closure(14,H)[0]==set(H)
    assert all((s&~b&~2).bit_count()<=1 for s,b in H)
    V,L=gatevec(14,G)
    assert rank(V)==13 and rank(projection(L))==12
    A=tuple(range(8))
    D=tuple(i for i in range(16) if L[i]<=union(L,A))
    assert D==tuple(range(9))
    assert rank(V[:8])==rank(V[8:])==rank(V[9:])==7 and rank(V[:9])==8
    P,info=check(V,L,8,1)
    assert sorted(P)==[A,tuple(range(8,16))]
    print("saturation",info)


def ring(length,b):
    # One extra triangle through the closing edge; first item is private.
    p=[1<<(b+j) for j in range(1,length+2)]
    return [(1<<b,1,x,y,0) for x,y in [(p[-1],p[0])]+list(zip(p[:length-1],p[1:length]))+[(p[-2],p[-1]),(p[-2],p[0])]]


def long_checks():
    for m in (15,33,94):
        G=ring(m,0)+ring(m+2,m+2)
        V,L=gatevec(2*m+6,G)
        p,info=check(V,L,3,2)
        assert info["long"]==4 and info['retry']==2
        assert not info['flat']
        print("long",m,price(V,L,p),info["nodes"],info["retry"])
    # Two large circuits in the same initial direct summand.
    for m in (14,32,108):
        G=[]
        for q in range(2):
            path=[2]+[8<<(j+m*q) for j in range(m)]+[4]
            G.extend((1,1,u,v,0) for u,v in zip(path,path[1:]))
        G.append((1,1,2,4,0))
        # All gates have positive triggers and zero offsets, so their
        # sparse quadratic incidence columns retain the whole function.
        L=[labels(g) for g in G]
        V=projection(L)
        assert len(factors(V))==1
        p,info=check(V,L,3,2)
        assert info["long"]>=2
        print('shared',m,price(V,L,p),info['nodes'])


def generic():
    from check_a_missing_gate_on_the_measured_square_cycle import square
    from check_many_unlocated_deletions_on_two_linked_parity_paths import masks,hidden
    F=pair(8,0,4,16,0)+pair(8,1,1,32,0)+square(1,2,4,0)+square(1,2,16,0)[:-1]
    N,rows,_=hidden(6,masks(6,F),9171)
    logs=[]
    ans,w=public(N,rows,2,5,2,logs)
    assert ans=="YES" and not raw.values(rows,raw.point(N,w))
    print("generic",N,len(rows),logs)


def mixed(sign):
    base,B,H,F=locks(1,sign,r=3)
    m=base.n
    n=m+6
    for i,b,u,v,e in fan(5):
        remap=lambda x: {1:4,2:8}.get(x,(x>>2)<<m)
        J=pair(remap(i),b,remap(u),remap(v),e)
        H+=J
        F+=J
    assert closure(n,F)[0]==set(H)
    assert all((s&~B&~b).bit_count()<=1 for s,b in F)
    N,rows,ids,_=emit(n,F,2,9162)
    ob=observe(N,rows)
    S=sorted(closure(n,ob.H)[0],reverse=True)
    assert len(S)==len(H)
    old=Recovered(n,S,4,2)
    assert old.d==7 and old.deficit==0
    print(N,len(rows),old.d,old.deficit)
    try: Exact(n,S,4,2)
    except ValueError as e: assert str(e)=="outside exact bounds"
    else: raise AssertionError
    job=Exact(n,S,4,3)
    assert (job.d,job.deficit)==(4,3)
    print(n,len(S),job.stats,job.d,job.deficit)
    for C in old,job:
        log={}
        a,w=C.trial(6+C.deficit,log)
        assert a==('YES' if sign else 'NO')
        print(a,log["steps"])
        def verify(w):
            x=ob.lift(w)
            assert not any(value(N,x,t) for t in rows)
            q=sum(x[v]<<j for j,v in enumerate(ids))
            assert all(q&s!=b for s,b in H)
        if sign:
            verify(w)
    split=two(n,S)
    assert (split is None)==sign
    hints=next(((j,b,g) for j in range(n) for b in (0,1) if (g:=greedy(S,n,1<<j,b<<j)) is not None),None)
    assert split==(None if sign else (3,16))
    assert (hints is not None)==sign
    if hints:
        verify(hints[2])
    print("visible",split,"greedy",hints)


if __name__=="__main__":
    fans()
    long_checks()
    compare_labels()
    generic()
    for sign in (False,True):
        mixed(sign)
    all_signs()
