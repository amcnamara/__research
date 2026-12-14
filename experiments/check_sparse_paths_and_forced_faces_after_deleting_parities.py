"""Compare sparse quotients before/after lifting, and count prism selectors."""
from collections import Counter
from itertools import combinations,product
from random import Random

from choosing_a_parity_branch_on_mixed_pigeonhole_guards import (
    Field,Selector,acquire,calls,controls,fixture,mixed,packet,probe)
from recovering_guarded_hole_menus_after_all_parities import (
    add,basis,eliminate,plane,polar,recover,search,selectors,solve,thin,values)
from recovering_forced_triples_from_compressed_polar_equations import restored
from matching_nonrooted_menus_by_their_graphic_differences import solve as graphic
from nonrooted_choices_on_faces_and_cubic_graphs import cubic,printed,rows,tetrahedron
from selecting_two_independent_families_of_hidden_triple_factors import common,witness


def model(B,y,force):
    """Even the forced-triple control starts with three bits and a local parity."""
    C=[{0} if y>>i&1 else set() for i in range(max(max(b) for b in B)+1)]
    F=[]
    n=0
    for b in B:
        X=[]
        for i in b:
            a=1<<n
            X.append(a)
            C[i].add(a)
            n+=1
        F.extend({a|v for v in X[j+1:]} for j,a in enumerate(X[:-1]))
        if force:
            F.append(set(X)|{0})
    return n,F+C


def rooted():
    for i in range(3,7):
        shuffled=[Random(j+33).sample(range(i+1),i+1) for j in range(i)]
        sparse=[[(j+s)%7 for s in range(i)] for j in range(7)]
        for name,B,target in (("permuted",shuffled,(1<<i)-1),
                              ("wrong",shuffled,(2<<i)-1),
                              ("cyclic",sparse,127)):
            n,F=model(B,target,False)
            N,G,h=eliminate(n,mixed(n,F,37))
            status,x,log=solve(N,G)
            assert status==("empty" if name=="wrong" else "verified")
            assert log[0][-1]==1+sum(2*len(b)-3 for b in B)
            if x is not None:
                assert not values(G,x)
            print(name,i,N,status,log[:2],flush=True)
    # Duplicated labels create local directions invisible to the parity.
    B=[(0,0,1,2),(2,0,1),(2,1,0,2)]
    n,F=model(B,7,False)
    N,G,h=eliminate(n,mixed(n,F,7))
    assert solve(N,G)[0]=="verified"
    for sign,pin in product(range(2),repeat=2):
        n,F,H,clauses,*_=fixture(3,pin,sign)
        m,J,lift,gates,free=acquire(clauses)
        M,R,back=eliminate(m,J)
        status,x,log=solve(M,R)
        if pin:
            assert status=="empty" and log[-1][0]=="Hall"
        else:
            assert status=="verified"
            check(clauses,lift(back(x)))
        print("shared",pin,sign,len(clauses),status,x)


def check(clauses,w):
    assert all(any(w[abs(a)]==int(a>0) for a in row) for row in clauses)


def nonrooted():
    forced=[]
    for y in range(16):
        if y.bit_count()%2:
            continue
        n,F=model(list(combinations(range(4),3)),y,True)
        m,G,section=eliminate(n,mixed(n,F,99))
        assert m==5 and len(G)==4 and recover(m,G) is None
        count=sum(not values(G,x) for x in range(1<<m))
        expected=sum(sum(((word.count(v)&1)<<v) for v in range(4))==y
                     for word in product(*combinations(range(4),3)))
        assert expected==count
        x,log=witness(m,G)
        assert x is not None and not values(G,x)
        assert log[0][-1]==6 and log[1]==("products",4+int(y==0))
        tried=0
        for d,H,back,embed in restored(m,G,[]):
            tried+=1
            st,w,trace=graphic(d,H)
            assert st=="verified" and not values(G,back(w)) and embed(back(w))==w
        assert tried==(5 if y==0 else 1)
        print("faces",y,count,log,tried,flush=True)
    for j in (1,2,3):
        M,y=tetrahedron(0 if j!=3 else 15)
        for sign in (0,1):
            n,F,H,(clauses,*_)=printed(M*j,y,sign)
            m,J,lift,gates,free=acquire(clauses)
            d,R,back=eliminate(m,J)
            x,log=witness(d,R)
            assert x is not None
            w=lift(back(x))
            check(clauses,w)
            print("printed",j,y,sign,len(clauses),d,x,log,flush=True)
            if j==2:
                s=Selector(w,clauses,sign)
                probe(Field(s.Q),s)
                assert s.variables[2*len(w)+1]==sign
                forced.append(sign)
    return forced


def mincut(B):
    n=max(max(b) for b in B)+1
    return min(sum(len({(x>>j)&1 for j in b})>1 for b in B)
               for x in range(1,1<<(n-1)))


def exchange():
    B=[(0,3,2),(1,2,0),(2,0,4),(3,4,1),(4,1,3)]
    assert mincut(B)==3
    m,G,sec=eliminate(*model(B,1,True))
    pairs={(1<<j,u) for j,f in enumerate(G) for a,b in [plane(polar(f))]
           for u in (a,b,a^b)}
    ordered=[(16,48),(8,4),(2,1),(1,3),(16,32),(8,8),(8,12),
             (2,25),(4,52),(4,54),(1,44),(16,16),(4,2),(1,47),(2,24)]
    assert pairs==set(ordered)
    I,lengths=common(*zip(*ordered))
    assert lengths==[1,1,1,1,3] and len(I)==5
    print("exchange",lengths,I)
    totals=Counter()
    for n in range(3,10):
        for j in range(30):
            rng=Random(240+j)
            for trial in range(10000):
                p=rng.sample(range(n),n)
                q=rng.sample(range(n),n)
                B=sorted(tuple(sorted(b)) for b in zip(range(n),p,q))
                if all(len(set(b))==3 for b in B) and mincut(B)==3:
                    break
            else:
                raise AssertionError("fixture generation")
            m,G,sec=eliminate(*model(B,n%2,True))
            P=list(map(polar,G))
            direct=[z for z in range(1<<n) if not z or plane(add(P,z))]
            hits,report=search(n,min(4,n),selectors(m,P))
            assert hits==direct and report["basis"]==len(hits)
            assert all(z.bit_count() in (0,1,4) for z in hits)
            extras=[z for z in hits if z.bit_count()==4]
            assert all((a&b).bit_count()<2 for a,b in combinations(extras,2))
            x,log=witness(m,mixed(m,G,j))
            assert x is not None
            totals[n,len(extras)]+=1
    print("regular",totals,flush=True)



def many_faces():
    for r in (3,6):
        B=[b for j in range(r) for b in combinations((0,3*j+1,3*j+2,3*j+3),3)]
        n,F=model(B,0,True)
        m,G,sec=eliminate(n,mixed(n,F,700+r))
        assert m==5*r and len(G)==4*r
        x,log=witness(m,G)
        assert x is not None and log[1]==("products",5*r)
        if r==6:
            assert not list(restored(m,G,[]))
        print("many",r,m,x,log,flush=True)


def boundary():
    for t in (4,6,8):
        for odd in (False,True):
            M,y=cubic(t,odd)
            n,F=rows(M,y)
            m,G,section=eliminate(n,mixed(n,F,37))
            P=thin(m,[polar(f) for f in G])
            assert m==t+1 and len(P)==2*t-1
            low=sum(plane(add(P,z)) is not None for z in range(1,1<<len(P)))
            assert low>=(1<<(t-1))-1
            count=sum(not values(G,x) for x in range(1<<m))
            assert bool(count)!=odd
            print("prism",t,odd,m,len(G),len(P),low,count,flush=True)


if __name__=="__main__":
    controls()
    rooted()
    exchange()
    many_faces()
    boundary()
    calls(packet(),nonrooted())
