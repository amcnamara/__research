"""Check arbitrary pin transport, including an internal wrong choice."""
from itertools import product
from random import Random
from collections import Counter
from a_false_colour_with_nonnegative_symmetric_pairs import instance,cuts,graphs
from signed_and_rational_pairs_on_the_same_false_triple import core
from testing_unique_matching_extensions_at_girth_eight_and_ten import cap,SOCKETS
from passing_three_port_choices_through_mixed_cubic_cuts import read,solve,graph
from pinned_one_in_three_on_an_irreducible_cubic_prism import decide_by_enumeration,one_in_three
from reading_three_girth_ports_from_the_signed_rare_rows import printed_rows,transformed,literal_score
from rainbow_matchings_in_the_compact_sat_source import RainbowSource
from lifting_the_three_colour_trials_to_every_signed_row import force
from choosing_a_parity_branch_on_mixed_pigeonhole_guards import controls, calls, packet, Field, Selector, probe


def replace_clause(T,z):
    q = len(T)//3
    edges = [i for i,(_,_,c) in enumerate(T) if c==z]
    ids = [z,q,q+1]
    A = list(T)
    for j,i in enumerate(edges):
        a,b,_ = A[i]
        A[i] = a,b,ids[j]
    A.extend((q+int(i>=3),q+int(i in (1,2,5)),ids[i//2]) for i in range(6))
    return A


def replace_bit(T,i):
    q = len(T)//3
    labels,p,layers = cap(SOCKETS[8])
    out = list(T)
    ids = [i]+list(range(len(T),len(T)+len(labels)-1))
    U = [[None]*3 for _ in labels]
    for j,L in enumerate(layers):
        U[p[j]][j] = T[i][j]
        for r,B in enumerate(L):
            for v in B:
                U[v][j] = q+r
    out[i] = tuple(U[0])
    out.extend(map(tuple,U[1:]))
    return out,ids[p[0]],ids[p[1]]


def tiny():
    # Cross-check a whole execution via decisions only, then every pattern
    # on the three outer and three of the interior bits against direct covers.
    T = [(x,y,(x+y)%3) for x in range(3) for y in range(3)]
    A = replace_clause(T,0)
    requests = Counter()
    def dec(U,P):
        requests[len(U)] += 1
        return decide_by_enumeration(U,P)
    for P,exists in (({},True),({0:1,27:1},False),({27:1,18:1},True)):
        assert (solve(graph(A),P,[],decision=dec) is not None)==exists
    print("ordinary oracle instances by size",requests)
    rows = [[i for i,t in enumerate(A) if t[c]==j] for c in range(3) for j in range(5)]
    positions = [0,5,7,9,10,11]
    num = 0
    for b in product((0,1,None),repeat=len(positions)):
        H = {i:v for i,v in zip(positions,b) if v is not None}
        W = solve(graph(A),{3*i:v for i,v in H.items()},[])
        assert (W is None)==(one_in_three(rows,H) is None)
        num += 1
    print("pin controls",num)


def signed(T,seed):
    A = replace_clause(T,0)
    B,i,j = replace_bit(A,len(T))
    H = replace_clause(B,len(B)//3-1)
    assert [cuts(graphs(X)[2])[2] for X in (T,A,B,H)]==[0,1,2,3]
    R,names = transformed(printed_rows(len(H)//3,H), Random(seed))
    try:
        RainbowSource(R)
    except ValueError as err:
        assert "connected" in str(err)
    else:
        raise AssertionError("expected a disconnected projection")
    off,on,true = (names[3*x+1] for x in (i,j,len(T)+1))
    u = [names[3*x+1] for x in range(3)]
    results = []
    for P,want in (([],1),([off],0),([on],0),([-off,true],1),
                   ([u[0]],1),([u[1]],0),([u[2]],1),([off,-on],0)):
        log = []
        Z = read(R,P,log=log)
        assert (Z is not None)==bool(want)
        results.append(int(Z is not None))
        if P==[off]:
            B0 = [x for x in log if x[0]=="cut"]
            assert [x[1:3] for x in B0]==[(13,3),(97,2),(13,3)]
            assert [len(x[3]) for x in B0]==[3,1,1]
            assert log[-1]==("ordinary",len(T))
        if P==[-off,true]:
            assert not literal_score(R,Z)
            assert Z[abs(u[2])]==int(u[2]>0)
            W = Z.copy()
            W.update({len(W)+1:0,len(W)+2:0})
            assert literal_score(force(R,off),W)==1
            D = force(R,true)
            assert not literal_score(D,W)
            if len(T)==117:
                sign = seed-37
                S = Selector(W,D,sign)
                pos = 2*len(W)
                assert S.variables[pos:pos+2]==bytes((1-sign,sign))
                probe(Field(S.Q),S)
                bit = S.variables[pos+1]
    print("signed",len(T),len(H),len(R),seed,off,on,true,results,flush=True)
    if len(T)==117:
        return bit


if __name__=="__main__":
    tiny()
    controls()
    out = [signed(core(),s) for s in (37,38)]
    for s in (37,38):
        signed(instance(),s)
    calls(packet(),out)
