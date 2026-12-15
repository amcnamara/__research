"""Compare actual prefix proofs, independent of the greedy solver."""
from collections import Counter
from itertools import combinations, product
from random import Random

import numpy as np

from a_missing_pair_in_the_cubic_ternary_space import member, split
from a_prescribed_colour_requiring_many_changes_of_square_line import hard
from choosing_a_square_line_by_successive_ternary_probes import (
    Trial, close, dimensions, f, multiplication, check_operators, images, check_restrictions,
)
from lifting_a_signed_reading_over_a_cactus_of_square_pieces import printed_rows, transformed
from ternary_cubic_closure_after_the_signed_choice_totals import (
    Closure, coordinates, both, buckets, reduce_affine,
)


def local():
    # External readings x,y,z,t with t=x+y+1-z. Internal top left q
    # sends q+1 across the twisted edge. All remaining edges are straight.
    x,y,z,q,c = np.eye(5,dtype=int)
    t = x+y+c-z
    Y = [q-z,-x-q-c-t,q+c-x,-z-q-y]
    for d in (2,3):
        P = Closure(4,d,[(f,f,1) for f in Y],True)
        print('local',d,P.summary())
        assert member(P,d,[y-x-c,z-t-c])==(d==3)

    I = np.eye(25,dtype=int)
    R = [[3*j+i for i in range(3)] for j in range(8)]
    for i in range(3):
        R.extend([[i,12+(i-1)%3,18+i],[3+i,15+i,21+i],
                  [6+i,12+i,15+i],[9+i,18+i,21+i]])
    V = reduce_affine(np.stack([sum(I[k] for k in B)-I[-1] for B in R]))
    x,y,z,t = [V[3*j+1]-V[3*j+2] for j in range(4)]
    for d in (2,3):
        B = Closure(V.shape[1]-1,d,[(V[i],V[j],0) for row in R for i,j in combinations(row,2)])
        print('local bits',d,B.summary())
        assert member(B,d,[y-x-V[-1],z-t-V[-1]])==(d==3)


def prices(T,flags,degree):
    R,Y,ends = coordinates(T.sides,T.E,T.req)
    V = T.V[list(flags)]
    W = np.stack([ends[j][0] for j in T.ports]+[np.eye(R.shape[1],dtype=int)[-1]])
    A = reduce_affine(np.vstack([R,V@W]))
    eq = [(a,a,1) for a in Y@A%3]
    L = Closure(A.shape[1]-1,2,eq,True)
    I = np.eye(len(T.M.triples)+1,dtype=int)
    B = np.stack([sum(x*I[t] for (x,_),t in T.E[j][2].items()) for j in T.ports]+[I[-1]])
    native = [sum(I[i] for i in row)-I[-1] for k in range(3)
              for row in buckets(T.M.triples,range(len(I)-1),k).values()]
    N = reduce_affine(np.vstack([native+[I[T.req]-I[-1]],V@B]))
    P = Closure(N.shape[1]-1,2,both(T.M.triples,N))
    assert (1 in P.tab)==(1 in L.tab)==(degree==2)
    if degree==3:
        assert 1 in Closure(A.shape[1]-1,3,eq,True).tab
    # The slope-to-incidence derivation in 03d4267ea supplies the cubic upper.
    print('pins',flags,'slope',L.summary(),'incidence',P.summary(),'degree',degree,flush=True)


def valid(H,flags):
    return close(H,flags,3) is not None


def quartic(H):
    n = H.shape[1]-1
    P = close(H,[],4)
    assert dimensions(P,n,4)==(64,64)
    A = multiplication(P,n,4)
    assert A.shape==(10,64,64) and check_operators(A)==(0,0)
    X = images(H,A)
    assert check_restrictions(X,[1,3,5]) and not check_restrictions(X,[1,3,5,18])
    pts,cost = split(P,n,4)
    ties = Counter()
    for w in pts:
        out = H@np.array(w+(1,))%3
        assert not (out[::2]*out[1::2]%3).any()
        ties[sum(int(x==y==0) for x,y in zip(out[::2],out[1::2]))]+=1
    print('quartic',P.summary(),len(pts),cost,ties,flush=True)
    assert len(pts)==64 and ties=={0:8,1:21,2:24,3:11}


def audit():
    local()
    U = hard(1)
    C,K = transformed(printed_rows(len(U)//3,U),Random(37))
    T = Trial(C,K[118])
    quartic(T.H)
    possible = set()
    ok = 0
    for pattern in product((0,1),repeat=11):
        flags = [2*i+j for i,j in enumerate(pattern)]
        if f.solution(T.U+[T.fix]+[T.L[i] for i in flags]):
            ok += 1
            possible.update(sum(w) for w in product(*[(0,1<<i) for i in flags]))
    assert ok==234 and len(possible)==95302
    # One of the two lines at each probed cell. Both-line probes are
    # covered by interpolation, not by this minimal obstruction census.
    sizes = Counter()
    bad = []
    for t in range(1,12):
        for ids in combinations(range(11),t):
            for bits in product((0,1),repeat=t):
                h = tuple(2*i+b for i,b in zip(ids,bits))
                m = sum(1<<i for i in h)
                if m in possible or not all((m^(1<<j)) in possible for j in h):
                    continue
                sizes[t]+=1
                if valid(T.H,h):
                    assert close(T.H,h,4) is None
                    bad.append(h)
    print('all',ok,len(possible),sizes,'cubic misses',bad,flush=True)
    assert sizes=={2:1,3:12,4:53,5:55,6:50,7:24,8:18}
    assert len(bad)==12 and bad[0]==(1,3,5,18) and all(len(h)==4 for h in bad)
    for flags in bad:
        prices(T,flags,3)
    h = tuple(range(0,12,2))
    assert sum(1<<i for i in h[:-1]) in possible
    assert sum(1<<i for i in h) not in possible
    n = reduce_affine(T.H[list(h)]).shape[1]-1
    P = close(T.H,h,2)
    assert dimensions(P,n,2)==(3,3) and not split(P,n,2)[0]
    assert check_operators(multiplication(P,n,2))==(2,1)
    assert not valid(T.H,h)
    prices(T,h,2)


if __name__=='__main__':
    assert __debug__
    audit()
