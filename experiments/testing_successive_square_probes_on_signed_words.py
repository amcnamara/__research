"""Check the original signs, retained prefixes, and two other selectors."""

from collections import Counter
from random import Random

from a_prescribed_colour_requiring_many_changes_of_square_line import hard
from choosing_a_square_line_by_successive_ternary_probes import (
    Trial, close, dimensions, f,
)
from lifting_a_signed_reading_over_a_cactus_of_square_pieces import (
    printed_rows, transformed, read as cactus,
)
from extending_a_prescribed_ternary_colour_along_opposite_pairs import read as junction
from forcing_both_lines_and_branching_on_one_ternary_arc import ring
from reading_a_prescribed_arc_with_one_affine_four_terminal_piece import read as replace


def choices(T,chosen):
    center = f.solution(T.U+T.L)
    hit = f.solution(T.U+[T.fix]+[T.L[i] for i in chosen])
    delta = f.plus(hit,center[::-1])
    return Counter(sum(bool(f.value(r,delta)) for r in row) for row in T.rows)


def test(seed):
    T = hard(1)
    C,K = transformed(printed_rows(66,T),Random(seed))
    for j in (118,121,124):
        key = K[j]
        A = Trial(C,key)
        n = A.H.shape[1]-1
        central = j==124
        root = [dimensions(close(A.H,[],d),n,d) for d in (2,3)]
        assert root==[(55,11),(156,55) if central else (146,54)]
        W = junction(C,key)
        assert W and bool(cactus(C,key))==central
        for d in (2,3,4):
            log = []
            X = A.search(d,log)
            end,flags = log[-1]
            bits = ''.join(str(i%2) for i in flags)
            print('base',key,root,d,end,bits,flush=True)
            if not X:
                assert not central and seed==37 and d==2 and bits=='000000'
                continue
            assert end=='choice'
            if not central:
                assert X!=W
                a,b = ('00000101100',6) if seed==37 else ('00001000101',4)
                assert bits==a and choices(A,flags)[3]==b
        if not central and seed==37:
            order = [1,3,5,18]+[2*i for i in range(11) if i not in {0,1,2,9}]
            log = []
            assert not A.search(3,log,order=order)
            assert log[-1][1][:4]==[1,3,5,18]
            assert A.search(4,[],order=order)


def expanded(k,seed):
    T = hard(k)
    C,K = transformed(printed_rows(len(T)//3,T),Random(seed))
    for j in (118,121,124):
        key = K[j]
        A = Trial(C,key)
        log = []
        assert A.search(4,log,True)
        assert log[0]==('paths',[k]*11,(22,11))
        h = [v%2 for v in log[-1][1]]
        if j!=124:
            assert min(h.count(i) for i in range(2))>=3*k
        order = [2*i+(i%2) for i in reversed(range(11*k))]
        W = A.search(4,[],True,order)
        assert W
        if j!=124:
            assert W==A.search('matrix',[],True,order)
        print('expanded',len(C),key,h.count(0),h.count(1),flush=True)


def other(k,seed):
    T = ring(k)
    C,K = transformed(printed_rows(len(T)//3,T),Random(seed))
    A = Trial(C,K[4])
    assert not junction(C,K[4]) and not cactus(C,K[4])
    assert replace(C,K[4],[])
    for d in (2,3):
        log = []
        assert A.search(d,log)
        print('ring',len(C),K[4],d,''.join(str(i%2) for i in log[-1][1]),flush=True)


if __name__=='__main__':
    assert __debug__
    for seed in (37,38):
        test(seed)
        for k in (2,4,8):
            expanded(k,seed)
        for k in (3,4,6):
            other(k,seed)
