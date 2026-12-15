"""Use the same signed and receiver paths as a024750d7, at minimum degree two."""
from checking_the_printed_losses_after_matching_graphic_choices import (
    Field, Selector, calls, controls, lift, packet, probe, score)
from printing_paired_edge_slots_after_eliminating_all_links import printed, transformed
from reading_a_paired_edge_after_the_last_label_parity import acquire,read,values
from recovering_paired_slots_by_testing_short_lists_of_selector_values import (
    evaluations,grouping,separate,units)
from testing_each_wedge_after_all_paired_matching_parities import actual, get, paired


def evaluate():
    # Full deterministic test on a symmetric subspace supported on a cycle.
    # A moment with such support has rank one only on a single site or an edge.
    m = 10
    A, D = [], []
    for i in range(m):
        for j in (i,(i+1)%m):
            s = (1<<i) | (1<<j)
            A.append([s if s & u else 0 for u in units(m)])
            D.append(s)
    P = [{1 | (2<<i)} for i in range(m)]
    # Each nonzero selector has a simple polar here. Test the actual
    # rank-one solutions of the *restricted* moment space independently.
    # At a general one-dimensional cell the selector test in separate()
    # can also retain extras, so check the actual field separation condition.
    for no,H in enumerate(evaluations(m,k=11)):
        words = {u | v | w for u in (0,*units(m)) for v in (0,*units(m))
                 for w in (0,*units(m))}
        synd = {sum(((h & x).bit_count()%2)<<j for j,h in enumerate(H)) for x in words}
        if len(synd)==len(words):
            assert separate(P,H,A,D,[]) == set(D)
            print("field",no,len(words),len(D))
            return
    raise AssertionError("no working field value")


def square():
    # The two types of bridge can link the very same two blocks.
    for same in (0,1):
        E = [(0,1,0),(1,2,same),(2,3,1),(0,3,1-same)]
        data = actual(E,1,1,False)
        M,d = paired(4,E,0,1)
        _,n,G,_,_ = get(M,d(1))
        H = transformed(n,G,389)[1]
        L = []
        blocks = grouping(n,H,L)
        assert blocks and L[-1] == ("stars",4,2,4,[14,14,18,18])
        print("square",same,data[:5],L[-1])


def trial(sign):
    for k in (0,1):
        n,C,P,restore = printed(k,sign,missing=True)
        d,G,expand,_,free = acquire(C)
        assert not free and d==n==76 and len(G)==90
        st,W,L = read(C,partition=grouping,fallback=False)
        assert L[1][-1]==223 and L[2]==("stars",5,1,2,[18]*5)
        assert L[3]==("menus",[57]*5,[25]*5,14)
        assert L[-1]==("range",0,2,2)
        print("signed",sign,k,len(C),st,L,flush=True)
        if k==0:
            assert st=="verified" and not score(C,W)
            u = lift(P,W)
            print("lifts",u,restore(u))
            S = Selector(W,C,sign)
            j = 2*len(W)
            assert S.variables[j:j+2]==bytes((1-sign,sign))
            probe(Field(S.Q),S)
            last = S.variables[j+1]
            del S
        else:
            assert st=="empty" and W is None
            prim = {abs(v):(u>>j&1)^int(v<0) for j,v in enumerate(P)}
            z = sum(prim[v]<<j for j,v in enumerate(sorted(prim)))
            bad = expand(z)
            assert lift(P,bad)==u and values(G,z) and score(C,bad)
            print("lost",score(C,bad))
    return last


if __name__=="__main__":
    evaluate()
    square()
    controls()
    calls(packet(),[trial(sign) for sign in (0,1)])
