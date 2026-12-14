"""Test the three-bit bound, coverage and detection of a lost promise."""
from collections import Counter
from itertools import product

from check_all_affine_moves_against_the_public_directions import answers
from check_selector_slices_for_a_product_in_mixed_guard_rows import subsets
from checking_the_two_crossing_factors_on_mixed_public_triples import dag
from choosing_two_affine_factors_by_their_common_difference import (
    add,apply,basis,column,compressed,cut,dirs,facets,first,pack,
    product_basis,kernel,restrict,solve,terms,thin,triangular,trials,units)
from deleting_a_product_from_a_mixed_guard_basis import BASE,mixed


def confirm(n,F):
    X=set(answers(n,F))
    status,x,t=solve(n,F,certify=True)
    assert (status=="verified" and x in X) or (status=="empty" and not X)
    assert all(step[3]<=3 for step in t if step[0]=="rank2")
    return t


def faults():
    F=[{9,3,5},{10,18,6},{4,12,36},{40},{48},{0,32,4,8,40,12,16,24}]
    assert len(answers(6,F))==14
    effects=[]
    for f in [F[0],F[-1]]:
        for g in facets(6,f):
            k,H,lift=restrict(6,F,[g])
            assert k==5 and len(thin(k,H))==5
            profile=Counter(len(basis(column(H,v))) for v in range(32))
            m=len(answers(k,H))
            if g=={8,2,4}:
                assert profile=={0:2,3:20,4:10}
                assert solve(k,H)[0]=="outside"
            else:
                assert confirm(k,H)
            effects.append((pack(g),m,dict(profile)))
    assert [u[1] for u in effects]==[10,9,9,9,11,8]
    print("six-bit cuts",effects)
    print("full six",confirm(6,F))


def five():
    F=mixed(5,BASE,253)
    P=product_basis(5,F)
    assert [u for u,_ in P]==[9,10,18,25,21]
    E=[add(F,u) for u,_ in P]
    report=[]
    for f in E:
        for g in facets(5,f):
            k,H,lift=restrict(5,E,[g])
            X=answers(k,H)
            assert X
            B=thin(k,H)
            # Verify the row promise itself by exhibiting a hyperplane.
            assert any(triangular(k,[add(B,t) for t in kernel(len(B),[u])])
                       for u in range(1,1<<len(B)))
            report.append((pack(g),len(X)))
    viable={}
    for v,d,p,_ in trials(5,E):
        K,G,t=cut(5,E,v)
        ok=[]
        for g in G:
            k,H,_=restrict(5,K,[g])
            ok.append(triangular(k,H))
        assert ok==[ok[0]]*len(ok)
        viable[v]=ok[0]
    assert viable=={5:True,14:True,17:True,26:False}
    print("five",report,viable,confirm(5,F),flush=True)


def boundary():
    F=[{1,3},{2},{1}]
    trace=confirm(2,F)
    assert trace[-2:]==[("factor",5,"zero"),("factor",6,"verified")]
    assert first(1,[{1}])==1
    print("both sections",trace)
    # The synthesis test attaining the three-bit bound.
    E=[{5},{6,18},{12},{24},{17,18}]
    probes={v:triangular(5,cut(5,E,v)[0]) for v,d,_,_ in trials(5,E) if d==3}
    assert probes=={1:True,2:True,3:True,8:False,9:False,10:False,11:False}
    assert all(d==3 for _,d,_,_ in trials(5,E))
    print("three bits",probes,confirm(5,E))
    for i in (2,3):
        n=3*i+3
        x,a,b=1,1<<(n-2),1<<(n-1)
        U=units(n)
        Y=U[1:i+1]
        pairs=zip(U[i+1:2*i+1],U[2*i+1:3*i+1])
        E=[{x|a},{x|b,Y[0]|b,b}]
        for j,(r,s) in enumerate(pairs):
            y=Y[j]
            E += [{y|r,y|s}^({y|Y[j+1]} if j+1<i else set()),{r|a},{s|b}]
        assert first(n,E) is None
        big=[compressed(n,E,V) for V,P in dirs(n,E,2) if len(V)>1]
        assert list(map(len,big))==[i+1]
        probes=[(v,d) for v,d,_,_ in trials(n,E)]
        assert sum(d==3 for _,d in probes)==(7 if i==2 else 0)
        assert all(d<=3 for _,d in probes)
        print("wide alternative",n,big,len(probes),confirm(n,E))


def census():
    table=Counter()
    guards=[subsets([a]+[a|b for b in units(3)[i+1:]])
            for i,a in enumerate(units(3))]
    for R in product(*guards):
        for i,q in enumerate(subsets(terms(3,2))):
            t=confirm(3,mixed(3,list(R)+[q],i+19))
            table[t[-1][0] if t else "short"]+=1
    print("all 8192",sorted(table.items()),flush=True)
    stats=Counter()
    for n in range(4,12):
        for seed in range(100):
            F=dag(n,seed)
            log=confirm(n,F)
            tail=next((t for t in reversed(log) if t[0]=="rank2"),None)
            stats[tail[3] if tail else 0]+=1
            if n<=7:
                E=thin(n,F)
                # Compare proposed directions with all rank-one directions.
                D={tuple(column(E,v)) for v in range(1,1<<n)
                   if len(basis(column(E,v)))==1}
                assert bool(D)==bool(first(n,E))
                if D or not E:
                    continue
                # Compare every qualifying plane with its exhaustive image.
                X={tuple(column(E,v)) for v in range(1,1<<n)
                   if len(basis(column(E,v)))==2}
                for V,P in dirs(n,E,2):
                    Y={c for c in X if all(a in (0,)+P for a in c)}
                    U=compressed(n,E,V)
                    assert len(Y)+1==1<<len(U)
                    assert all(tuple(column(E,apply(U,r))) in Y
                               for r in range(1,1<<len(U)))
    print("800 last kernel dimensions, zero for no plane",sorted(stats.items()),flush=True)


if __name__=="__main__":
    faults()
    five()
    boundary()
    census()
