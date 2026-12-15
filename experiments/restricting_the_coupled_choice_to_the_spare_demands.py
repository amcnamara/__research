"""The first slot outside both special groups fixes the last real parity."""
from functools import reduce
from operator import xor

from checking_the_printed_losses_after_matching_graphic_choices import lift,score,undo
from reading_two_capacity_tests_on_the_same_hidden_slots import read,select,values
from two_families_of_odd_demands_on_the_same_slots import fixture,offered,rows


def source(t,s,extra):
    M,y,d=offered(t,extra,s,True)
    # First member in both pairs makes the positive assignment.
    good=[T[s+1] for T in M[:2*t-1]]+[T[i+1] for i,T in enumerate(M[2*t-1:])]
    assert reduce(xor,good,0)==y^d
    # First 2*t+1 slots real. The last ordinary position in each special
    # group repeats the first name, using the second member if necessary.
    fixed=[T[s+1] for T in M[:2*t+1]]
    fixed[t-1]=M[t-1][s+2]
    if extra:
        fixed[2*t-1]=M[2*t-1][s+3]
    n,F=rows(M+[[0,d]],y)
    assert n==(2*t+s-1)*(s+4)+1
    F.append({1<<(n-1)})
    forced=sum(1<<(i*(s+4)+T.index(v)-1)
               for i,(T,v) in enumerate(zip(M,fixed)))
    h=s-2
    live={1<<((2*t+1+i)*(s+4)+j):1<<(s*i+j)
          for i in range(h) for j in range(s)}
    def restrict(f):
        g=set()
        for a in f:
            mask=a&~forced
            if mask&~sum(live):
                continue
            g^={sum(j for i,j in live.items() if mask&i)}
        return frozenset(g)
    reduced={restrict(f) for f in F}-{frozenset()}
    wanted={frozenset({0}|{1<<(i*s+j) for i in range(h)}) for j in range(s)}
    allbits=(1<<(s*h))-1
    wanted.add(frozenset({1<<j for j in range(s*h)}|({0} if s%2 else set())))
    for i in range(h):
        a=[1<<(i*s+j) for j in range(s)]
        wanted.update(frozenset(x|y for y in a[k+1:]) for k,x in enumerate(a[:-1]))
    assert sum(j for j in live.values())==allbits
    assert reduced==wanted
    if s%2==0:
        # Two copies of each old hole share a primary. A spare has its
        # own copy in each half. The neutral vacancy has no primary bit.
        r=h//2
        p=s//2
        twin={1<<(i*s+j):1<<((i%r)*p+j%p) for i in range(h)
              for j in range(s) if i//r==j//p}
        def shrink(f):
            g=set()
            for a in f:
                if not a&~sum(twin):
                    g^={sum(x for t,x in twin.items() if a&t)}
            return frozenset(g)
        got={shrink(f) for f in reduced}-{frozenset()}
        expect={frozenset({0}|{1<<(i*p+j) for i in range(r)}) for j in range(p)}
        for i in range(r):
            a=[1<<(i*p+j) for j in range(p)]
            expect.update(frozenset(x|y for y in a[k+1:]) for k,x in enumerate(a[:-1]))
        assert got==expect
    for b in (0,1):
        st,_,log=select(M,y^(b*d),flow=False)
        assert st==("verified" if b else "empty")
        assert log[-1]==("minimum",2*t+1-2*b)
    return len(reduced)


def printed(sign,pin):
    n,F,H,C,_,P,_=fixture(3,pin,sign,s=4,neutral=True)
    st,W,L=read(C,flow=False)
    assert st==("verified" if pin else "empty")
    assert L[-1]==("minimum",7-2*pin)
    x=None
    if pin:
        u=lift(P,W)
        x=undo(n,u)
        assert not score(C,W) and not values(H,u) and not values(F,x)
    print("neutral",sign,pin,n,len(C),st,L[-1],x,flush=True)


if __name__=="__main__":
    for t in (3,4,7):
        for s in (3,4,5,6,7,12):
            assert source(t,s,False)==source(t,s,True)
    print("36 exact restrictions",flush=True)
    for sign in (0,1):
        for pin in (1,0):
            printed(sign,pin)
