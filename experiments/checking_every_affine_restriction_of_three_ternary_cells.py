"""Cap three on all affine flats of the open triple and all intact products."""
from itertools import product, combinations
from collections import Counter
import numpy as np
from a_missing_pair_in_the_cubic_ternary_space import member
from ternary_cubic_closure_after_the_signed_choice_totals import Closure,reduce_affine

def tile(m):
    a,b,y,d,u=np.eye(5,dtype=int)
    c=b+y-a
    e=c+d
    f=u+a-d
    H=np.array([u-a,f-d,b-y,a-c,c-d,e,e-f,u+y-b])[:2*m]%3
    return H,np.array([a,b,c,d,e,f,y])%3,u


def flats():
    for k in range(5):
        for piv in combinations(range(4),k):
            slots=[(i,j) for i,p in enumerate(piv) for j in range(p+1,5) if j not in piv]
            for vals in product(range(3),repeat=len(slots)):
                R=np.zeros((k,5),int)
                R[range(k),list(piv)]=1
                for ij,c in zip(slots,vals): R[ij]=c
                yield R

def census():
    H,V,u=tile(3)
    P=np.array([p+(1,) for p in product(range(3),repeat=4)])
    T=P@H.T%3
    P=P[~(T[:,::2]*T[:,1::2]%3).any(1)]
    cnt=Counter()
    for R in flats():
        A=reduce_affine(R)
        vals=sorted(set(P[~(P@R.T%3).any(1)]@V[-1]%3))
        if len(vals)==3:
            cnt[3,0]+=1
            continue
        h=H@A%3
        for d in (2,3,4):
            C=Closure(A.shape[1]-1,d,[(x,y,0) for x,y in zip(h[::2],h[1::2])],True)
            if member(C,d,[(V[-1]-x*u)@A%3 for x in vals]):
                cnt[len(vals),d]+=1
                break
        else:
            raise ValueError(R)
        if d==4 and cnt[len(vals),d]==1:print('needs four',R.tolist())
    assert cnt=={(0,2):910,(1,2):765,(1,3):241,(2,3):164,
                 (2,2):162,(3,0):154,(0,3):56}
    assert len(P)==12 and sum(cnt.values())==2452
    for v in list(V)+[-V[4]-V[5]]:
        assert set(P@v%3)=={0,1,2}
    print("all affine flats",len(P),cnt)


def intact():
    from choosing_a_square_line_by_successive_ternary_probes import (
        dimensions, independent,
    )
    H,V,u=tile(4)
    P=np.array([p+(1,) for p in product(range(3),repeat=4)])
    T=P@H.T%3
    P=P[~(T[:,::2]*T[:,1::2]%3).any(1)]
    C=Closure(4,3,[(x,y,0) for x,y in zip(H[::2],H[1::2])],True)
    assert len(P)==5 and dimensions(C,4,3)==(5,5)
    assert len(independent(np.stack([x*y%3 for x in P.T for y in P.T]).T))==5
    assert set(P@V[-1]%3)=={0,1,2}
    print("intact",P.tolist(),C.summary())


if __name__=="__main__":
    assert __debug__
    census()
    intact()
