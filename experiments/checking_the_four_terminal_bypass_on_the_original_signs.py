"""Pin the seam in mixed coordinates and return the actual old word."""
from forcing_both_lines_and_branching_on_one_ternary_arc import (
    Random, ring, transformed, printed_rows)
from checking_the_signed_ternary_square_witness import (
    Selector, probe, Field, force, score, calls, controls, packet)
from reading_a_prescribed_arc_with_one_affine_four_terminal_piece import read
from checking_a_growing_opposite_pair_cycle_against_two_line_changes import grid
from counting_the_zero_indicator_on_an_opened_ternary_arc import circulant
from a_prescribed_colour_requiring_many_changes_of_square_line import hard
from extending_a_prescribed_ternary_colour_along_opposite_pairs import read as dev
from choosing_signed_squares_on_both_sides_of_a_two_edge_cut import read as cactus


def trial(k,g):
    T=ring(k,g)
    n=len(T)//18
    markers=[]
    for seed in (37,38):
        C,K=transformed(printed_rows(6*n,T),Random(seed))
        L=[]
        W=read(C,K[4],L)
        assert W and not score(C,W)
        assert L[-1][0]==n and L[-1][2]==n-4
        V=W|{len(W)+1:0,len(W)+2:0}
        assert [score(force(C,K[j]),V) for j in (1,4,7,10,13,16)]==[1,0,1,1,1,0]
        if n<=52:
            assert read(C,K[13]) is False
            assert read(C,K[16])
            assert dev(C,K[4]) is None
            assert dev(C,K[76])
            if not g:
                assert cactus(C,K[4]) is None
                assert cactus(C,K[76])
        if k==4 and not g:
            D=Selector(V,force(C,K[4]),seed-37)
            j=2*len(V)
            assert D.variables[j:j+2]==bytes((38-seed,seed-37))
            probe(Field(D.Q),D)
            markers.append(D.variables[j+1])
        print("joint",k,g,seed,len(C),K[4],K[13],L[-1], flush=True)
    return markers


def compare():
    for seed in (37,38):
        for T,p in [(circulant(9,(-1,0)),10),(hard(1),118),(grid(7),4),
                    (ring(6,reflected=False),4)]:
            C,K=transformed(printed_rows(len(T)//3,T),Random(seed))
            result=[]
            for f in (cactus,dev,read):
                W=f(C,K[p])
                if W:
                    assert not score(C,W) and W[abs(K[p])]==int(K[p]>0)
                result.append(None if W is None else bool(W))
            print("prior",len(C),seed,K[p],result)
            assert result=={810:[True,None,None],990:[None,True,None],
                            3780:[None,True,None],2160:[True,True,True]}[len(C)]


if __name__=="__main__":
    compare()
    controls()
    for k,g in ((3,0),(4,0),(6,0),(4,4),(7,5),(25,10),(100,20)):
        markers=trial(k,g)
        if markers:
            out=markers
    calls(packet(),out)
