"""Direct cut checks for the two-way guard table and literal order pressure."""
from itertools import product

from guard_witness_lists_on_a_tree_of_permission_cuts import (
    accepts, basis, bits, moments, tree_activities)
from ordered_activities_from_guard_signatures import activities


def chain(h):
    if h<2:
        raise ValueError
    rows=[((2<<i)|(1<<(i+h)),1) for i in range(h-1)]
    rows.append(((1<<h)|(1<<(2*h-1)),1))
    rows.extend((2<<j,1) for j in range(h,2*h-1))
    rows.append((0,1))
    return rows


def scene(h):
    return chain(h),[((1<<h)-1,0),(((1<<h)-1)<<h,0)]


def tree(h):
    def go(lo,hi):
        if hi==lo+1:
            return lo,h+lo
        mid=(lo+hi)//2
        return go(lo,mid),go(mid,hi)
    return go(0,h)


def comb(h):
    shape=(0,h)
    for i in range(1,h):
        shape=((shape,i),h+i)
    return shape


def parity(rows,x):
    return sum(((m&x).bit_count()%2)<<i for i,(m,b) in enumerate(rows))


def direct(rows,tests,shape,log):
    # For each cut, enumerate all external assignments before using just
    # the actual legal conditions on the internal coordinates.
    n=len(rows)
    count=[0,0]
    def check(S,H):
        expected={}
        for x in range(1<<n):
            y=x&S
            if all(((m&x).bit_count()^b)&1 for i,(m,b) in enumerate(rows)
                   if (y>>i)&1):
                incoming=parity(rows,x^y)&S
                outgoing=parity(rows,y)&~S
                key=incoming|outgoing|(parity(tests,y)<<n)
                expected.setdefault(key,set()).add(y)
        assert expected.keys()==H.keys()
        for key,R in H.items():
            W={x for _,x in R.values()}
            assert W<=expected[key]
            assert len(W)==len(R)==len(basis(moments(n,x) for x in expected[key]))
        count[0]+=1
        count[1]+=len(H)
    groups=tree_activities(rows,tests,shape,log=log,trace=check)
    return groups,count


def small():
    n=3
    nodes=keys=0
    for masks in product(range(8),repeat=3):
        for bias in range(8):
            rows=[(m,(bias>>i)&1) for i,m in enumerate(masks)]
            tests=[(3,1),(6,0)]
            _,(a,b)=direct(rows,tests,((2,0),1),[])
            nodes+=a
            keys+=b
    print('cyclic',4096,nodes,keys,flush=True)


def stress(h):
    n=2*h
    rows,tests=scene(h)
    logs=[]
    if h<=6:
        X=[x for x in range(1<<n) if accepts(rows,tests,x)]
        Y,_=direct(rows,tests,tree(h),logs)
        W=Y[3]
        assert len(W)==len(basis(moments(n,x) for x in X))
        halves=((1<<(h//2))-1)
        S=halves|(halves<<h)
        T=((1<<n)-1)^S
        inward={parity(rows,x&T)&S for x in X}
        outward={parity(rows,x&S)&T for x in X}
        assert len(inward)>1 and len(outward)>1
        actual=(len(X),sum(x&1 and x>>(n-1) for x in X),len(inward),len(outward))
    else:
        W=tree_activities(rows,tests,tree(h),64,logs)[3]
        assert activities(rows,tests,0,5000) is None
        actual=None
    H=[]
    G=tree_activities(rows,tests,comb(h),32,H,degree=0)
    assert max(x[1] for x in logs)==4 and max(x[1] for x in H)==3
    assert all(accepts(rows,tests,x) for x in W+G[3])
    hits=[x for x in W if x&1 and x>>(n-1)]
    assert hits
    print('chain',n,actual,len(W),len(hits),max(x[2] for x in logs),flush=True)


if __name__=='__main__':
    small()
    for h in (4,5,6,20,32):
        stress(h)
