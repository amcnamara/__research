"""Move one polynomial across all six links, with and without the request."""
from itertools import combinations,combinations_with_replacement
import numpy as np

from separating_two_arcs_by_a_centred_ternary_change import (
    neg,MISS,Random,transformed,printed_rows,
)
from choosing_a_square_line_by_successive_ternary_probes import (
    Trial,dimensions,independent,f,
)
from choosing_a_signed_arc_with_one_condition_on_six_terminals import (
    table,boundary,positive,
)
from a_missing_pair_in_the_cubic_ternary_space import Piece,split
from ternary_cubic_closure_after_the_signed_choice_totals import reduce_affine


def evaluate(M,d):
    return np.stack([
        np.prod(M[:,m],axis=1)
        for k in range(d+1)
        for m in combinations_with_replacement(range(M.shape[1]),k)]).T%3


def check_rank(H,n,d,goal):
    q,_=split(H,n,d)
    assert len(q)==goal
    G=evaluate(np.array(sorted(q)),2)
    assert len(independent(G))==goal
    assert H.n-len(H.tab)==goal


def projection(F,seed):
    """Actual option indices from the original signs, without naming a cut."""
    _,center,(P,G,e,g,value)=next(positive(F.E,F.D,F.req))
    S=set(range(8))
    for u in combinations(range(8),4):
        if u[0]:
            continue
        U=set(u)
        rim,_=boundary(P,U)
        if len(rim)!=6 or not {e,g}<=set(rim):
            continue
        R=(g,e)+tuple(t for t in rim if t not in (g,e))
        B,D=[table(P,V,R) for V in (U,S-U)]
        if len(B)==len(D)==45:
            break
    else:
        raise AssertionError("no cut")
    assert len(B.keys()&D.keys())==23
    assert all(not a[1] for a in B.keys()&D.keys())
    print("cut",seed,F.key,R,U,value,flush=True)

    def raw(e,t):
        return (f.value(f.L(1+e),center)+G[e]*t)%3
    # The cut indices refer to physical triples even on the receiving shore.
    for V,L in ((U,B),(S-U,D)):
        names={u for i in V for j in F.D[i][0] for u in F.E[j][:2]}
        for m in (1,2):
            pins=[(j,raw(j,t)) for j,t in zip(R[:m],(0,value))]
            Q=Piece(F.E,names,pins,terminal_count=6)
            goal=63 if m==1 else 16
            H=Q.native(3)
            assert dimensions(H,Q.N.shape[1]-1,3)==(goal,goal)
            check_rank(H,Q.N.shape[1]-1,3,goal)
            pts,o,cost=Q.options(H)
            target={tuple(raw(j,t[R.index(j)]) for j in Q.ends)
                    for t in L if m==1 or t[1]==value}
            assert len(target)==(45 if m==1 else 11)
            assert set(pts)==target and sum(o.values())==goal
            J=Q.slopes(3)
            ds=dimensions(J,Q.Y.shape[1]-1,3)
            if m==1:
                assert ds==(88,46)
            else:
                assert ds==(16,16)
                check_rank(J,Q.Y.shape[1]-1,3,goal)
            print("read",m,len(pts),goal,ds,cost,flush=True)

    for pinned in (False,True):
        cols=[]
        rhs=[]
        for j,L in enumerate((B,D)):
            for t in sorted(L):
                if not pinned or t[1]==value:
                    cols.append(t[1:])
                    rhs.append(j*int(t[1]!=0))
        M=np.array(cols)
        # Compute one shared row, zero on B and e^2 on D. The constant
        # and the two nonzero colours cover every indicator via the total.
        for indicator,degree in ((True,3-int(pinned)),(False,4-int(pinned))):
            X=np.column_stack((M==1,M==2)).astype(int) if indicator else M
            b=np.array(rhs)
            for d in (degree-1,degree):
                T=evaluate(X,d)
                A=reduce_affine(np.column_stack([T,-b]))
                assert (A is not None)==(d==degree)
            assert not ((T@A[:-1,-1]-b)%3).any()
            print("separator",pinned,indicator,degree,len(b),flush=True)


if __name__=="__main__":
    assert __debug__
    T=neg(MISS)
    for seed in (37,38):
        C,K=transformed(printed_rows(len(T)//3,T),Random(seed))
        projection(Trial(C,K[100]),seed)
