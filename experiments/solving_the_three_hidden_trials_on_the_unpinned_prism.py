"""Actual printed words through the unpinned collapse. Controls use only public rows."""
from collections import defaultdict
from itertools import product
from random import Random
from asking_an_unpinned_triple_decision_on_the_same_equations import unpinned, check as imposed
from carrying_the_coherent_false_pin_through_the_prism import check as paired
from freezing_six_prism_zeros_by_one_regular_socket_table import compile_rows
from reading_the_frozen_tiles_without_the_original_triple_order import Public
from reading_a_single_request_already_inside_the_unpinned_rows import read
from complete_the_signed_triples_by_cubic_linear_algebra import cubic
from signed_and_rational_pairs_on_the_same_false_triple import core
from forcing_every_surviving_triple_in_the_twisted_colouring import tests
from choosing_a_prescribed_triple_on_two_toroidal_grids import make
from choosing_one_signed_cover_by_two_matching_parities import search,identify
from check_unconditioned_three_occurrence_native_sources import transformed,literal_score
from rainbow_matchings_in_the_compact_sat_source import printed_rows,RainbowSource
from lifting_the_three_colour_trials_to_every_signed_row import force
from choosing_a_parity_branch_on_mixed_pigeonhole_guards import controls,calls,packet,Field,Selector,probe
from isolating_each_exterior_clause_of_a_signed_cubic_choice import tests as isolation
import twin_edge_copies_in_a_cubic_signed_colour_pin as twin


def isolate_all(C):
    # A local check of each degree-three separating cube. Pure clauses
    # lose at most one incidence when the three rare bits of z change.
    M = RainbowSource(C)
    rare,group,local = {},{},defaultdict(list)
    by = defaultdict(list)
    for i,(A,(r,s)) in enumerate(zip(M.source.cores,M.local)):
        z = M.triples[i][2]
        rare[A.sites[r.bit_length()-1]] = z
        for k in A.sites:
            group[k] = z
        local[z].append(A)
    for J in M.source.outside:
        ids = set(map(abs,J))
        if ids.intersection(rare):
            assert len(ids)==3 and len({rare[i] for i in ids})==3
        else:
            z, = {group[i] for i in ids}
            by[z].append(J)
    base = M.old_word(set(range(len(M.triples))),pay=False)
    for z,rows in by.items():
        assert len(rows)==4
        for i,J in enumerate(rows):
            S = list(map(abs,J))
            delta = [0]*4
            for bits in product(range(2),repeat=3):
                W = {u:1-base[u] for A in local[z] for u in A.sites}
                W.update(zip(S,bits))
                for A in local[z]:
                    assert sum(W[u]<<j for j,u in enumerate(A.sites)) in A.legal
                for j,K in enumerate(rows):
                    delta[j] += (-1)**sum(bits)*int(not any(W[abs(a)]==int(a>0) for a in K))
            assert list(map(abs,delta))==[int(i==j) for j in range(4)]
    assert len(by)==M.q
    return 4*len(by)


def trials(seed):
    out = []
    for i,count in enumerate((6,0,6)):
        U,_,_ = unpinned(tests(core()),{i:1})
        C,_ = transformed(printed_rows(len(U)//3,U),Random(seed))
        def decide(T,pin):
            sols = cubic(T,len(T)//3)
            assert len(sols)==12
            valid = [s for s in sols if pin in s]
            assert len(valid)==count
            return valid[0] if valid else False
        W = read(C,decide)
        assert bool(W)==bool(count) and W is not None
        if not count:
            print("cubes",seed,isolate_all(C))
        else:
            assert not literal_score(C,W)
        out.append(count)
    print("internal",seed,len(C),out,flush=True)


def public(T,seed):
    R = tests(T)
    U,_,_ = compile_rows(R)
    C,K = transformed(printed_rows(len(U)//3,U),Random(seed))
    A = Public(C)
    assert len(A.T)==len(T)
    assert identify(A.M.triples) is None
    first = [K[3*sum(R,[]).index(i)+1] for i in range(3)]
    if len(T)==117:
        sols = cubic(A.T,39)
        assert [sum(A.fold.owner[A.rare[x][0]] in S for S in sols) for x in first]==[6,0,6]
        def take(T,i):
            return next((J for J in sols if i is None or i in J),False)
        expected = [1,0,1]
    else:
        def take(T,i):
            return search(T,i,[])
        expected = [1,1,0]
    result = []
    bit = None
    for i,a in enumerate(first):
        W = A.search(take,a)
        assert W is not None
        result.append(int(bool(W)))
        if not W:
            continue
        W.update({len(W)+1:0,len(W)+2:0})
        assert [literal_score(force(C,l),W) for l in first]==[int(j!=i) for j in range(3)]
        if i==0 and len(T)==117:
            sign = seed-37
            S = Selector(W,force(C,a),sign)
            k = 2*len(W)
            assert S.variables[k:k+2]==bytes((1-sign,sign))
            probe(Field(S.Q),S)
            bit = S.variables[k+1]
    assert result==expected
    print("public",len(T),seed,len(C),first,result,flush=True)
    return bit


def twins(seed):
    T,wrong,other = twin.triples(twin.pattern(3))
    R = tests(T)
    U,_,_ = compile_rows(R)
    C,K = transformed(printed_rows(len(U)//3,U),Random(seed))
    A = Public(C)
    x,y = [K[3*sum(R,[]).index(i)+1] for i in (wrong,other)]
    S,Z = transformed(printed_rows(len(T)//3,A.T),Random(17))
    M = RainbowSource(S)
    assert twin.recover(S)
    i,j = (A.fold.owner[A.rare[a][0]] for a in (x,y))
    w = twin.native(M,Z[3*i+1])
    assert abs(Z[3*j+1]) in M.source.cores[w].sites
    def take(P,a):
        for V in (P,[(v,u,z) for u,v,z in P]):
            for L in twin.recipes(V):
                if a is None or a in L:
                    return L
    W = A.search(take)
    assert W and W[abs(x)]!=int(x>0) and literal_score(C,W)==0
    print("twins",seed,len(C),x,y)


if __name__=="__main__":
    imposed()
    paired(unpinned)
    controls()
    small,_,_ = compile_rows([(0,1,2)])
    D = printed_rows(17,small)
    assert isolate_all(D)==isolation(D,RainbowSource(D))==68
    bits = []
    for s in (37,38):
        trials(s)
        twins(s)
        bits.append(public(core(),s))
        public(make(3),s)
    calls(packet(),bits)
