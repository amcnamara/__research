"""Check deterministic pre-readout lists on recovered guard charts."""
from itertools import product
from random import Random

from ordered_activities_from_guard_signatures import (
    accepts, activities, evaluate, moments, representatives, units)
from one_guard_readouts_by_binary_group_products import Evaluation
from recovering_independent_polar_components_from_mixed_rows import basis, recover
from checking_the_readout_after_recovering_mixed_polar_families import (
    answers, growing, mixed, multiply)
from testing_affine_identities_when_the_mixed_polar_has_rank_two import (
    linear_chart, mix)
from acquiring_an_order_before_mixed_affine_readouts import fill, order
from charging_affine_tests_in_recovered_polar_pairs import enlarged


def dimension(n,X,d):
    return len(basis(moments(n,x,d) for x in X))


def small():
    checks=hits=changed=0
    n=3
    for a,b,c in product(range(8),range(4),range(2)):
        rows=[(a&6,a&1),((b&2)<<1,b&1),(0,c)]
        for u,v in product(range(8),repeat=2):
            tests=[(u,0),(v,0)]
            expected={}
            for x in range(8):
                if accepts(rows,[],x):
                    key=((x&u).bit_count()&1)+2*((x&v).bit_count()&1)
                    expected.setdefault(key,[]).append(x)
            for d in range(3):
                got=activities(rows,tests,d)
                assert got.keys()==expected.keys()
                for key,X in got.items():
                    assert set(X)<=set(expected[key])
                    assert dimension(n,X,d)==len(X)==dimension(n,expected[key],d)
                    for x in X:
                        T=[x>>i&1 for i in range(n)]
                        trial=Evaluation(rows,tests,T,2)
                        assert trial.out[key]==1
                        y=trial.witness(key)
                        assert y in expected[key]
                        changed+=x!=y
                        hits+=1
                checks+=4
    print('syndromes',checks,'backtraces',hits,'changed',changed,flush=True)


def crossing(m):
    # At the middle cut the identity submatrix has full rank. The suffix
    # is a chain, so only m+1 different suffix changes ever occur there.
    heads=[(1<<(i+m),0) for i in range(m)]
    chain=[(1<<(i+1),0) for i in range(m,2*m-1)]+[(0,1)]
    tests=[(1,0)]
    log=[]
    got=activities(heads+chain,tests,2,2*m+2,log)
    assert log[m-1][0]==m+1
    assert len(got[1])==1+(m-1)+((m-1)*(m-2))//2
    assert all(accepts(heads+chain,tests,x) for x in got[1])
    assert activities(heads+chain,tests,0,m) is None
    assert activities(heads+[(0,1)]*m,tests,0,2*m+2) is None
    print('full cut',m,max(a for a,b in log),len(got[1]),flush=True)


def profile(w):
    return max(len(basis(a>>j for a,b in w.flags[:j])) for j in range(len(w.flags)))


def terminal(t,bad):
    n,F=growing(t,bad)
    H=mixed(n,F,37)
    w=fill(n,H,order(n,H,1,[]))
    log=[]
    got=representatives(n,H,w,log=log)
    assert got is not None
    # Direct original assignments, then pull the returned words to the
    # unmixed coordinates for the complete evaluation-rank comparison.
    L=mix(n,Random(37))
    Y=[sum(((((h>>1)&z).bit_count()^h)&1)<<i for i,h in enumerate(L)) for z in got]
    X=answers(*growing(0,bad))
    if t:
        # A true last bit of the eleven-bit core disables the whole tail.
        X=[x|(z<<11) for x in X if x<1024
           for z in range(2048) if z.bit_count()&1]
    assert set(Y)<=set(X)
    assert len(got)==dimension(n,Y,2)==dimension(n,X,2)
    u=units(n)
    filters=[{u[i]|u[j] for i in range(n) for j in range(i)},
             multiply({1,4},{32,128})]
    V=linear_chart(n,filters,37)
    counts=[sum(not evaluate(f,x) for x in X) for f in filters]
    if not t and not bad:
        assert counts==[4,9]
    for j,g in enumerate(V):
        assert [evaluate(g,x) for x in got]==[evaluate(filters[j],x) for x in Y]
        for flip in (0,1):
            assert any(evaluate(g,x)==flip for x in got)==any(
                evaluate(filters[j],x)==flip for x in X)
    print('terminal',n,bad,len(w.tests),profile(w),max(a for a,b in log),
          len(X),len(got),counts,flush=True)


def components(t,k):
    n,F=enlarged(t,k)
    H=mixed(n,F,37)
    w=recover(n,H,4)
    log=[]
    got=representatives(n,H,w,log=log)
    assert got and len(w.tests)==k
    assert len(got)==dimension(n,got,2)
    if t==1:
        assert len(got)==dimension(n,answers(n,H),2)
    print('components',n,k,profile(w),max(a for a,b in log),len(got),got[0],flush=True)


if __name__=='__main__':
    small()
    crossing(32)
    for t,bad in product(range(2),repeat=2):
        terminal(t,bad)
    for t,k in ((1,1),(2,2),(3,2)):
        components(t,k)
