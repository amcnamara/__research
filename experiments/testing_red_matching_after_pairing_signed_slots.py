"""Pass the *decision* question back to an oracle after every proposed edge."""
from collections import Counter
from itertools import combinations,product
from random import Random

from checking_the_printed_losses_after_matching_graphic_choices import lift,score
from reading_two_capacity_tests_on_the_same_hidden_slots import select as single
from recovering_paired_slots_of_an_arbitrary_red_matching import (
    acquire,choices,paired,read,select,signed,values)
from recovering_a_prescribed_red_matching_from_two_idle_pools import select as corners


def by_decision(decide):
    def engine(E,lo,hi,log):
        V={x for a,b,c in E for x in (a,b)}
        def possible(U,k):
            if not U:
                return k==0
            if len(U)%2 or k<0 or 2*k>len(U):
                return False
            F=[e for e in E if e[0] in U and e[1] in U]
            # Retain isolated vertices created on the chosen branch.
            if len({x for a,b,c in F for x in (a,b)})!=len(U):
                return False
            return decide(U,F,k)
        for k in range(max(lo,0),min(hi,len(V)//2)+1):
            if not possible(V,k):
                continue
            J=[]
            while V:
                u=min(V)
                for j,(a,b,c) in enumerate(E):
                    if u in (a,b) and a in V and b in V and possible(V-{a,b},k-c):
                        J.append(j)
                        V=V-{a,b}
                        k-=c
                        break
                else:
                    raise ValueError("inconsistent decision answer")
            assert k==0
            return "verified",J
        return "empty",None
    return engine


def tiny(V,E,k):
    # Test double only. Deliberately independent of incidence matching code.
    return any(len({x for a,b,c in J for x in (a,b)})==len(V)
               and sum(c for a,b,c in J)==k for J in combinations(E,len(V)//2))


def scrambled(M,y,rng):
    d=max([y]+[v for X in M for v in X]).bit_length()
    T=[(1<<i)|rng.getrandbits(i) for i in range(d)]
    rng.shuffle(T)
    def mix(x):
        z=0
        while x:
            b=x&-x
            z^=T[b.bit_length()-1]
            x^=b
        return z
    R=[]
    z=mix(y)
    for X in M:
        t=rng.getrandbits(d)
        R.append({mix(v)^t for v in X})
        z^=t
    rng.shuffle(R)
    return R,z


def small():
    rng=Random(231)
    hist=Counter()
    for w in product((-1,0,1),repeat=6):
        E=[(a,b,c) for (a,b),c in zip(combinations(range(4),2),w) if c>=0]
        if not all(c in w for c in (0,1)):
            continue
        if min(sum(i in (a,b) for a,b,c in E) for i in range(4))<2:
            continue
        M,d=paired(4,E)
        for k in range(3):
            if k>w.count(1) or 2-k>w.count(0):
                continue
            direct=any(w[i]>=0 and w[5-i]>=0 and w[i]+w[5-i]==k for i in range(3))
            R,y=scrambled(M,d(k),rng)
            a,_,_=select(R,y,by_decision(tiny))
            b,_,_=select(R,y)
            assert a==("verified" if direct else "empty") and b in ("outside",a)
            hist[a,b]+=1
    print("all eligible four-vertex calls",sum(hist.values()),sorted(hist.items()))


def gap():
    # Two cycles with cumulative changes two and three. The lattice is full.
    E=[(o+i,o+h+(i+j)%h,1-j)
       for h,o in [(2,0),(3,4)] for i in range(h) for j in range(2)]
    M,d=paired(10,E)
    for i in range(6):
        a,_,log=select(M,d(i))
        b,_,_=select(M,d(i),by_decision(tiny))
        assert b==("verified" if i in (0,2,3,5) else "empty")
        assert log[-1]==("range",0,5,1) and a==("outside" if 0<i<5 else b)
        print("two cycles",i,a,b)


def prints():
    E=[(a,b,int((a,b) in [(0,1),(2,3)]))
       for a,b in combinations(range(4),2) if (a,b)!=(1,3)]
    M,d=paired(4,E,0,1)
    for sign in (0,1):
        for i in (0,1):
            n,F,(C,_,P)=signed(M,d(i),sign)
            r,G,expand,gates,free=acquire(C)
            assert r==n and not free
            T,y,back=choices(n,G)
            assert single(T,y)[0]==corners(T,y)[0]=="outside"
            a,W,log=read(C)
            assert log[-1]==("range",0,2,2)
            b,Q,_=read(C,by_decision(tiny))
            assert a==b==("empty" if i else "verified")
            if not i:
                for U in W,Q:
                    x=lift(P,U)
                    assert not score(C,U) and not values(F,x)
                print("direct",sign,i,n,len(C),gates,log,"words",lift(P,W),x)
            else:
                assert W is None and Q is None and values(F,x)
                prim={abs(v):(x>>j&1)^int(v<0) for j,v in enumerate(P)}
                bad=expand(sum(prim[v]<<j for j,v in enumerate(sorted(prim))))
                assert lift(P,bad)==x and score(C,bad)
                print("direct",sign,i,n,len(C),gates,log,"lost",score(C,bad))


if __name__=="__main__":
    small()
    gap()
    prints()
