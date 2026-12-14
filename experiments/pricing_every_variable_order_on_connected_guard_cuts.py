"""Distinguishable residual languages for guards reading independent bits."""
from random import Random

from guard_witness_lists_on_a_tree_of_permission_cuts import (
    accepts, basis, tree_activities)
from sampling_a_character_threshold_across_a_branching_cut import family, certify


def bicut(M,S):
    # Put first the heads with permission masks M, then the free bits.
    z=S>>len(M)
    return (len(basis(m&~z for i,m in enumerate(M) if (S>>i)&1))
           +len(basis(m&z for i,m in enumerate(M) if not (S>>i)&1)))


def guards(M,d):
    return [(m<<len(M),0) for m in M]+[(0,1)]*d


def literal(M,d):
    rows=guards(M,d)
    N=1<<len(rows)
    legal=[x for x in range(N) if accepts(rows,[],x)]
    equality=0
    for S in range(N):
        future={}
        for x in legal:
            future.setdefault(S&x,set()).add(x&~S)
        residual=len({frozenset(L) for L in future.values()})
        bound=1<<bicut(M,S)
        assert residual>=bound
        equality+=residual==bound
    return N,equality


def all_three():
    checks=equal=0
    for A in range(512):
        N,eq=literal([(A>>(3*i))&7 for i in range(3)],3)
        checks+=N
        equal+=eq
    print('distinct languages',checks,equal,flush=True)


def paired(M,t):
    if isinstance(t,int):
        m=M[t]
        return (t,len(M)+m.bit_length()-1) if m.bit_count()==1 else t
    return paired(M,t[0]),paired(M,t[1])


def trial(h):
    M,shape,vertices,edges=family(h,True)
    d=h*len(vertices)
    root=paired(M,shape)
    if h==1:
        print('small tree cuts',literal(M,d),flush=True)
    n=d+len(M)
    rng=Random(701)
    peaks=[]
    for j in range(24):
        names=list(range(n))
        rng.shuffle(names)
        order=[i for i in names if i<len(M)]
        cut,_=certify(h,M,vertices,edges,order)
        S=sum(1<<i for i in names[:names.index(order[cut])+1])
        w=bicut(M,S)
        assert w>=h*h
        peaks.append(w)
    log=[]
    rows=guards(M,d)
    tests=[((1<<len(M))-1,0)]
    got=tree_activities(rows,tests,root,1<<(h+1),log,degree=2 if h<=2 else 0)
    assert got and all(accepts(rows,tests,x) for x in got[1])
    assert max(x[1] for x in log)==h
    print('tree',h,n,max(x[2] for x in log),len(got[1]),min(peaks),max(peaks),flush=True)


if __name__=='__main__':
    all_three()
    for h in (1,2,3):
        trial(h)
