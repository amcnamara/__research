"""A missing product stays unavailable even after decoding the old matrix.

From anonymous proper clauses, repair the *rank* by changing which
existing products are used. No read of an omitted name is allowed.
"""
from collections import deque
from itertools import combinations
from random import Random

from choosing_a_single_parity_from_masked_trigger_products import (
    Reader, basis, bit, inspect, ok, parity, relabel, rename, shorten,
    signs, source, support,
)


def majority(rows,m):
    count=[0]*m
    for v in rows:
        for i in support(v):
            count[i]+=1
    return sum(1<<i for i,n in enumerate(count) if 2*n>m)


def complete(rows):
    m=len(rows)
    diffs=[]
    for x in rows:
        votes=[]
        d=x^rows[0]
        for y in rows:
            key=d^y
            z=min(rows,key=lambda t:(t^key).bit_count())
            if 4*(z^key).bit_count()>=m:
                return
            votes.append(y^z)
        diffs.append(majority(votes,m))
    start=majority([x^d for x,d in zip(rows,diffs)],m)
    return [start^d for d in diffs]


def repair(R):
    """Even a false completion can only remove terms after checking."""
    rows=complete(R.rows)
    m=len(R.rows)
    if not rows or any(not (v>>i)&1 for i,v in enumerate(rows)):
        return R
    if any((x>>j^y>>i)&1 for i,x in enumerate(rows) for j,y in enumerate(rows)):
        return R
    missing=[x&~y for x,y in zip(rows,R.rows)]
    color={}
    for i in range(m):
        if i in color:
            continue
        color[i]=0
        search=deque([i])
        while search:
            v=search.popleft()
            for u in support(missing[v]):
                if u not in color:
                    color[u]=1-color[v]
                    search.append(u)
                elif color[u]==color[v]:
                    return R
    part=[sum(1<<i for i in color if color[i]==b) for b in (0,1)]
    candidate=[v&part[color[i]] for i,v in enumerate(rows)]
    assert all((x&~y)==0 for x,y in zip(candidate,R.rows))
    products={(i,j):t for (i,j),t in R.products.items() if candidate[i]>>j&1}
    ans=Reader(R.pins,R.cleared,candidate,products)
    return ans if len(ans.pivots)<len(R.pivots) else R


def choose(n,rows,bits):
    R=inspect(set.union(*shorten(rows)))
    if R is None:
        return bits(n)
    return repair(R).choose(n,bits)


def partner(v):
    d=3 if parity(v&3)==0 else 12 if parity(v&12)==0 else 15
    return v^d


def missing(k,cap,rng):
    V=signs(k)
    m=len(V)
    assert k>=4
    base=set()
    color={}
    deg=[1]*m
    for i,v in enumerate(V):
        j=V.index(partner(v))
        assert i!=j and partner(V[j])==v and parity(V[j]&v)
        if i<j:
            base.add((i,j))
            color[i]=rng.getrandbits(1)
            color[j]=1-color[i]
    assert 2*len(base)==m
    pairs=list(combinations(range(m),2))
    rng.shuffle(pairs)
    for i,j in pairs:
        if deg[i]>=cap or deg[j]>=cap or color[i]==color[j]:
            continue
        if (i,j) in base or not parity(V[i]&V[j]):
            continue
        base.add((i,j))
        deg[i]+=1
        deg[j]+=1
    return base


def test(k,cap):
    rng=Random(16555+13*k+cap)
    V=signs(k)
    m=len(V)
    lost=missing(k,cap,rng)
    n,F,(x,y),tags,prods=source(k,(1<<m)-1,omit=lost)
    cols,rows=rename(n,F,rng)
    R=inspect(set.union(*shorten(rows)))
    assert R
    full=complete(R.rows)
    A=repair(R)
    mask=choose(n,rows,rng.getrandbits)
    # Geometry and witness data enter after all decisions.
    ids={cols[v]:i for i,v in enumerate(tags)}
    U=[V[ids[t]] for t in R.pins]
    assert full==[sum(parity(v&w)<<j for j,w in enumerate(U)) for v in U]
    assert len(A.pivots)<=2*k
    if cap==1:
        assert len(R.pivots)>=m-k
    assert all(v in R.products for v in A.products)
    available={abs(cols[u]) for u in prods.values()}
    assert all(a in available for a in map(abs,A.products.values()))
    X,Y=[relabel(word,cols) for word in (x,y)]
    assert ok(rows,X) and ok(rows,Y)
    D=X^Y
    assert not D&~A.cleared
    for _ in range(100):
        s,u=rng.getrandbits(m),rng.getrandbits(m)
        t=rng.randrange(1,1<<len(A.pivots))
        v=sum(1<<A.pivots[j] for j in support(t))
        z=A.transpose(u)
        score=parity(A.mask(u,s,t,rng.getrandbits(n))&D)
        assert score==parity(s&~z)^parity(v&z)
    print("lost",k,m,cap,len(lost),n,len(F),"ranks",
          len(R.pivots),len(A.pivots),"kept",len(A.products),parity(mask&D),flush=True)


def pullback(k):
    """Replace each signed product by its actual defining conjunction.
    One draw has disjoint odd support at many gate outputs. Count the
    independent old positions in the pair terms after cancellation.
    """
    rng=Random(8225+k)
    active=(1<<len(signs(k)))-1
    n,F,(x,y),pins,P=source(k,active)
    cols,rows=rename(n,F,rng)
    A=inspect(set.union(*shorten(rows)))
    assert A
    perm={t:j for j,t in enumerate(A.pins)}
    u=sum(1<<perm[cols[t]] for j,t in enumerate(pins) if j%2)
    s=((1<<len(pins))-1)^u
    a=A.mask(u,s,1,0)
    products={(pins[i],j+1) for (i,j),v in P.items() if a&bit(cols[v])}
    touched={v for edge in products for v in edge}
    assert len(touched)>=len(pins)
    assert len(products)==sum(bool(a&bit(cols[v])) for v in P.values())
    print("dummy degree two",k,len(pins),len(products),len(touched),flush=True)


if __name__=="__main__":
    for k in (6,7):
        test(k,1)
        pullback(k)
    test(7,3)
