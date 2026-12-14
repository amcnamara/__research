"""Signed wheel without a low-degree chart. Direct audits of slot and support lists."""
from itertools import combinations
from random import Random

from checking_the_printed_losses_after_matching_graphic_choices import (
    lift,score,undo)
from dropping_forced_pairs_before_a_menu_overlap_tree import prune,tree
from nonrooted_choices_on_faces_and_cubic_graphs import printed
from reading_short_rows_on_a_connected_two_mark_graph import (
    acquire,basis,choices,partial,residual,short_words,solve,values)


def wheel(k):
    # Hub 0, rim units 4<<i. A complete tour gives the sum of all marks.
    return [[0,4<<i,(4<<((i+1)%k))^((1,2,3)[i%3])] for i in range(k)]


def compare():
    rng=Random(43)
    pairs=high=0
    for _ in range(240):
        n=rng.randrange(2,8)
        D=rng.sample(range(1,1<<n),rng.randrange(1,min(21,1<<n)))
        words={sum(((z&v).bit_count()%2)<<i for i,v in enumerate(D))
               for z in range(1<<n)}-{0}
        for d in range(1,7):
            W=short_words(D,d)
            assert set(W)=={v for v in words if v.bit_count()<=d}
            assert len(residual(D,W))+len(basis(W))==len(basis(D))
            pairs+=1
    print("support lists",pairs)
    for _ in range(90):
        n=rng.randrange(2,6)
        M=[set(rng.sample(range(1<<n),rng.randrange(1,min(11,1<<n)+1)))
           for i in range(rng.randrange(1,6))]
        sums={0}
        for X in M:
            sums={s^v for s in sums for v in X}
        for y in range(1<<n):
            expected="verified" if y in sums else "empty"
            st,x,log=tree(M,y,n+1)
            assert st==expected
            if x is not None:
                assert all(v in X for v,X in zip(x,M))
            high+=1
    print("all targets",high)
    for n in (1,17,257):
        M=[{0,1,2}]*n
        I,V=partial(M,{1,3})
        assert len(I)==n and len(V)==min(4,3**n)
        print("repeated",n,len(V))
    # Tree without a hidden degree order, and a collision-first control.
    for k in (6,12,30,60):
        M=wheel(k)
        if k<=30:
            rng.shuffle(M)
        else:
            for j in range(0,k,6):
                M[j:j+6]=rng.sample(M[j:j+6],6)
        for y in (0,1):
            t=(4<<k)-4
            st,x,log=tree(M,t^y,8)
            assert st==("empty" if y else "verified")
            print("wheel",k,y,log,flush=True)
    k=9
    M=wheel(k)
    t=(4<<k)-4
    for j in range(3):
        v=4<<(k+j)
        M.insert(0,[0,1,v])
        t^=v
    for y in (0,1):
        st,x,log=prune(M,t^y,1)
        assert st==("empty" if y else "verified")
        print("forced",y,st,log,flush=True)


def signed():
    k=12
    for s in (0,1):
        for y in (0,1):
            n,F,H,(C,mark,P)=printed(wheel(k),((4<<k)-4)^y,s)
            n,G,expand,_,_=acquire(C)
            M,t,back=choices(n,G)
            st,out,log=tree(M,t,8)
            assert st==("empty" if y else "verified")
            if out is not None:
                w=back(sum(T[a] for T,a in zip(M,out)))
                W=expand(w)
                x=lift(P,W)
                assert not score(C,W) and not values(H,x) and not values(F,undo(n,x))
            else:
                assert values(H,x)
            print("signed wheel",k,s,y,len(C),x,log,st,flush=True)


if __name__=="__main__":
    compare()
    signed()
