"""A single public pass lists all extensions of the first edge on both signed cores."""
from itertools import combinations
from random import Random

from a_false_colour_with_nonnegative_symmetric_pairs import instance
from check_unconditioned_three_occurrence_native_sources import transformed
from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,Selector,calls,controls,packet,probe,score)
from complete_the_signed_triples_by_cubic_linear_algebra import cubic
from lifting_the_three_colour_trials_to_every_signed_row import force,prior
from rainbow_matchings_in_the_compact_sat_source import printed_rows,projection
from signed_and_rational_pairs_on_the_same_false_triple import core
from undoing_public_ports_before_choosing_a_signed_triple import read


def compare(T,expected,seed):
    q = len(T)//3
    C,K = transformed(printed_rows(q,T),Random(seed))
    log = []
    m,W = read(C,log)
    assert log[0][0]=="closure" and W and len(W)==sum(expected)
    prior(m)
    rare = [K[3*i+1] for i in range(3)]
    choices = [[(J,X) for J,X in W if X[abs(v)]==int(v>0)] for v in rare]
    assert list(map(len,choices))==expected
    assert all(not score(C,X) for J,X in W)
    print("read",len(C),seed,rare,log,expected,flush=True)
    # Independently score the trial at every indexed solution. A true cover
    # supplies a nonnegative and integral pair table by its outer product.
    for i,J0 in enumerate(choices):
        for _,X in J0:
            U = X | {len(X)+1:0,len(X)+2:0}
            assert [score(force(C,v),U) for v in rare]==[int(i!=j) for j in range(3)]
    if q==48:
        X = choices[0][0][1]
        U = X | {len(X)+1:0,len(X)+2:0}
        S = Selector(U,force(C,rare[0]),seed-37)
        j = 2*len(U)
        assert S.variables[j:j+2]==bytes((38-seed,seed-37))
        probe(Field(S.Q),S)
        return S.variables[j+1]


def direct(T):
    q = len(T)//3
    U = [t for t in T if all(x!=y for x,y in zip(t,T[1]))]
    for a,b in combinations(range(3),2):
        M,_ = projection(U,range(len(U)),a,b)
        assert len(M)==q-1
    for pin in [(),(1,)]:
        for d in (2,3):
            L = []
            S = cubic(T,q,pin,d,L)
            if d==2:
                assert S is None
            if d==3 and pin:
                assert S==[] and L[0][-1]
            print("pin",q,pin,d,L,flush=True)


if __name__=="__main__":
    controls()
    last = []
    for T,c in [(core(),[6,0,6]),(instance(),[38,0,26])]:
        direct(T)
        for seed in (37,38):
            r = compare(T,c,seed)
            if r is not None:
                last.append(r)
    calls(packet(),last)
