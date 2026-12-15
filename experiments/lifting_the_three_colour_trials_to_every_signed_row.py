"""Blind recovery of the tiled correspondence instance from mixed compact clauses."""
from random import Random

from affine_component_profiles_for_three_shore_sat_matchings import component_matching
from check_unconditioned_three_occurrence_native_sources import transformed
from checking_the_printed_losses_after_matching_graphic_choices import (
    Field,Selector,calls,controls,packet,probe,score)
from positive_triple_probes_on_signed_cyclic_sat_matchings import positive_probe_matching
from rainbow_matchings_in_the_compact_sat_source import printed_rows,rainbow_word
from testing_cubic_choices_against_direct_coverage import fixture
from three_shore_exact_covers_from_equal_kernel_columns import kernel_matching,rational_matching
from three_shore_sat_matching_by_independent_color_parities import ranked_matching
from forcing_every_surviving_triple_in_the_twisted_colouring import triples
from undoing_public_ports_before_choosing_a_signed_triple import read
from itertools import product
from collections import defaultdict


def grow(T):
    n = len(T)//9
    assert n*9==len(T)
    ports = defaultdict(set)
    for a,b,e in T:
        ports[0,a//3].add(e)
        ports[1,b//3].add(e)
    def slot(s,u,e):
        return 3*(5*(u//3)+2+sorted(ports[s,u//3]).index(e))+u%3
    G = [(slot(0,a,e),slot(1,b,e),e)
         for a,b,e in T]
    for side,u,r,j in product(range(2),range(n),(0,1),range(3)):
        e = len(G)//3
        for c in range(3):
            x = 3*(5*u+2+j)+c
            y = 3*(5*u+r)+c
            G.append((x,y,e) if side==0 else (y,x,e))
    return G


def prior(model):
    T = model.triples
    q = model.q
    results = []
    for f in kernel_matching,rational_matching,positive_probe_matching:
        d = f(q,T)
        assert d.status=="above two uses"
        results.append((d.dimension,d.classes,d.max_uses))
    r = ranked_matching(q,T)
    c = component_matching(q,T)
    assert r.status=="rank cap" and c.status==(
        "rank cap" if q==16 else "nonaffine or over cap")
    assert rainbow_word(T,q) is None
    print("old readers",q,results,r.rank,c.trials,flush=True)


def force(C,literal):
    u = max(abs(x) for row in C for x in row)+1
    return tuple(C)+tuple((literal,a*u,b*(u+1)) for a,b in product((-1,1),repeat=2))


def check(T,seed,labels,counts,rounds):
    q = len(T)//3
    C,K = transformed(printed_rows(q,T),Random(seed))
    L = []
    model,R = read(C,L,cap=2 if q==16 else 3)
    U = [K[3*i+1] for i in labels]
    codes = [[W for _,W in R if W[abs(u)]==int(u>0)] for u in U]
    assert [len(G) for G in codes]==counts
    assert all(not score(C,W) for _,W in R)
    assert all(tag[0]=="contract" for tag in L[:rounds]) and L[rounds][0]=="closure"
    print("signed",seed,q,len(C),L[:rounds+1],L[-1],U,counts,flush=True)
    if q<=210:
        prior(model)
    # Test explicitly charged literal requests on the first expansion.
    if q==210:
        for u,n in zip(U[:2],counts):
            H = []
            _,J = read(C,H,pins=(u,))
            assert len(J)==n
            print("requested",u,H[-1])
    W = codes[0][0].copy()
    W.update({len(W)+1:0,len(W)+2:0})
    D = force(C,U[0])
    assert not score(D,W) and score(force(C,U[1]),W)==1
    if q==1050:
        sign = seed-37
        S = Selector(W,D,sign)
        j = 2*len(W)
        assert S.variables[j:j+2]==bytes((1-sign,sign))
        probe(Field(S.Q),S)
        print("original",len(D),len(W),sign)
        return S.variables[j+1]


if __name__=="__main__":
    controls()
    last = []
    for seed in (37,38):
        check(fixture(16,134),seed,[42,7],[1,0],0)
        T = triples()
        for stage in range(3):
            bit = check(T,seed,[0,1,2],[13,0,22],stage)
            if bit is not None:
                last.append(bit)
            if stage<2:
                T = grow(T)
    calls(packet(),last)
