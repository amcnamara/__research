"""Two transversal computations supply five distinct attainable pairs on every unbalanced opening."""
from collections import Counter
from random import Random
from reading_either_end_of_a_cut_ternary_square_network import (
    f, open_rows, open_basis, random_graph, missing, grid)
from counting_the_zero_indicator_on_an_opened_ternary_arc import circulant


def two_lines(E, cells, e):
    A=open_basis(E,cells,e,0)
    m=(A[1][0]-A[0][0])%3
    hit={(a,b):S for a,(b,S) in enumerate(A)}
    if m==0:
        B=open_basis(E,cells,e,1)
        hit.update({(a,b):S for b,(a,S) in enumerate(B)})
    else:
        rows=open_rows(E,cells,e)
        C,L=f.equations(rows)
        delta=f.plus(f.L(len(E)+1),f.L(e+1,-m))
        selected,_=f.choose(C+[delta],L)
        if len(selected)!=len(cells):
            return None
        for j in range(3):
            sol=f.solution(C+[L[t] for t in selected]+[f.plus(delta,f.L(0,-j))])
            if sol is None:
                return None
            pair=tuple(f.value(f.L(t+1),sol) for t in (e,len(E)))
            assert (pair[1]-m*pair[0])%3==j
            hit[pair]=[tuple(f.value(x,sol) for x in r) for r in rows]
    assert len(hit)==5 and all(t in f.STATES for S in hit.values() for t in S)
    return hit


def unbalanced(E,cells,e):
    C,_=f.equations(open_rows(E,cells,e))
    B={}
    for r in C:
        u,v=r
        f.add(B,(u&~(1|(1<<(e+1))|(1<<(len(E)+1))),
                 v&~(1|(1<<(e+1))|(1<<(len(E)+1)))))
    return len(B)==len(C)


def check():
    R=Random(811)
    counts=Counter()
    for n in range(1,16):
        for i in range(32):
            E,cells=random_graph(n,R)
            if not unbalanced(E,cells,0):
                counts["balanced"]+=1
                continue
            A=two_lines(E,cells,0)
            assert len(A)==5
            m=len(set(x for x,y in A))
            k=len(set(y for x,y in A))
            assert m==k==3
            counts["unbalanced"]+=1
    print("random",dict(counts))
    for T,e in [(grid(4),0),(missing(),0)]+[(circulant(n),1) for n in (6,9,12,30,99)]:
        sides,E=f.identify(T)
        cells=f.squares(sides,E)
        assert unbalanced(E,cells,e)
        A=two_lines(E,cells,e)
        if e==1:
            assert set(A)=={(x,y) for x in range(3) for y in range(3) if (x==2)==(y==1)}
        print("opened",len(cells),e,sorted(A))


if __name__=="__main__":
    check()
