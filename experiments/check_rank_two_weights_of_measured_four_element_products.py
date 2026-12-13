"""Check the split components, both original measured signs and twelve masking examples."""
from collections import Counter
from functools import reduce
from itertools import combinations,product
from operator import xor
from random import Random

from check_four_element_planes_of_a_measured_sat_pair import (
    counterexample, g, signed_frames)
from rank_two_weights_of_measured_four_element_products import (
    F, GRAPH, LINES, evaluated, factor, graph, incidence, mul, weights, wedge_matrix)
from semilinear_shift_grouping import independent, linear


def sq(x):
    return mul(x,x)


def split_columns(z):
    x,y,r = graph(z)&3,(graph(z)>>2)&3,graph(z)>>4
    return x,y,sq(x),sq(y),r,sq(r)


def census():
    images = []
    for L,(_,u,v) in zip(LINES,GRAPH,strict=True):
        a,b,c,_ = (split_columns(z) for z in L)
        p,q = [i^j for i,j in zip(a,b)],[i^j for i,j in zip(a,c)]
        def minor(i,j):
            return mul(p[i],q[j])^mul(q[i],p[j])
        # Coordinates x,y,x',y',z,z'.
        assert not (minor(0,1) or minor(2,3))
        assert minor(0,4)==minor(1,2)==minor(3,5)
        assert minor(1,4)==minor(0,3)==minor(2,5)
        for k in range(16):
            x,y = k&3,k>>2
            coeff = (minor(0,2)^minor(1,3)^minor(4,5),
                     minor(1,5),minor(0,5),minor(3,4),minor(2,4),
                     minor(1,3),minor(1,2),minor(0,3),minor(0,2))
            mono = (1,x,y,sq(x),sq(y),mul(x,sq(x)),mul(x,sq(y)),mul(sq(x),y),mul(y,sq(y)))
            assert reduce(xor,(mul(t,m) for t,m in zip(coeff,mono)))==int(k in L)
        w = sum((((u>>i&v>>j)^(v>>i&u>>j))&1)<<k
                for k,(i,j) in enumerate(combinations(range(6),2)))
        images.append(w | sum(1<<(15+k) for k in L))
    assert [len(independent(cols)) for cols in (images,[i>>15 for i in images],
                                               [i&32767 for i in images])]==[9]*3
    # Independent split-coordinate enumeration, all 4^9 possible images.
    def small(ac,ad,bc,bd,aq,bq,cp,dp,pq):
        vals = (0,ac,ad,bc,aq,bc,bd,ad,bq,0,cp,ad,dp,bc,pq)
        for i,j,k,l,m,n in minors:
            if mul(vals[i],vals[j])^mul(vals[k],vals[l])^mul(vals[m],vals[n]):
                return False
        return True
    key = {x:i for i,x in enumerate(combinations(range(6),2))}
    minors = [(key[a,b],key[c,d],key[a,c],key[b,d],key[a,d],key[b,c])
              for a,b,c,d in combinations(range(6),4)]
    assert sum(small(*w) for w in product(range(4),repeat=9))==364
    for k,a,b in product(range(7),range(4),range(4)):
        for c in range(1 if k<5 else 4):
            w = weights(k,a,b,c)
            factor(wedge_matrix(6,GRAPH,w))
            if k<5 and b==sq(a):
                assert sum(w)==1 and w[4*k+a]==1
    print("wedge, incidence and joint ranks 9, 9, 9; 364 decomposable images among 4^9")


def parity_sum(points,w):
    return reduce(xor,(mul(incidence(w[0],z&15),incidence(w[1],z>>4)) for z in points),0)


def original():
    counterexample()
    signed_frames()
    tables = tuple(tuple(g(i,z) for z in range(16)) for i in range(2))
    rejected = [0]*20
    rejected[4] = rejected[8] = 1
    try:
        evaluated(tables,4,[rejected,weights(1,0,0)])
    except ValueError as e:
        assert "rank exceeds two" in str(e)
    else:
        raise AssertionError("spurious two-plane weight admitted")
    rng = Random(183781)
    count = Counter()
    for pin in (0,1):
        for h,k in product(range(7),repeat=2):
            for trial in range(8):
                target = (pin<<4) | (4 if trial<4 else rng.randrange(16))
                z = [x for x in range(256) if tables[0][x&15]^tables[1][x>>4]==target]
                coeffs = [weights(j,*[rng.randrange(4) for _ in range(3)]) for j in (h,k)]
                result = evaluated(tables,target,coeffs)
                value = reduce(xor,result)
                assert value==parity_sum(z,coeffs)
                count[pin,"cases"]+=1
                count[pin,"offset changes"]+=int(bool(result[1]))
                count[pin,"repeat changes"]+=int(bool(result[2]))
                count[pin,"nonzero"]+=int(bool(value))
                if value and trial<4:
                    count[pin,"original nonzero"]+=1
    assert all(count[pin,k] for pin in (0,1) for k in ("offset changes","repeat changes","original nonzero"))
    print("both signs",dict(count))


def branch(slope):
    """Coordinates X,Y with a chosen slope parallel to X=0, preserving the quadratic part."""
    return (lambda z:(z&3,z>>2)) if slope==4 else (lambda z:((z>>2)^mul(slope,z&3),z&3))


def gate(kind,seed,z):
    # Returned equation is a four-bit residual, followed by one outgoing bit.
    if kind<10:
        side,s = divmod(kind,5)
        a,b = (z>>(4*side))&15,(z>>(4*(side^1)))&15
        x,y = branch(s)(a)
        left = mul(x,y)^(y&2)^2^(3*seed)
        return (left<<(2*side))|(mul(b&3,b>>2)<<(2*(side^1))),x&1
    if kind==11:
        z = (z&15)|(sq((z>>4)&3)<<4)|(sq(z>>6)<<6)
    cols=(1,3,15,10,4,4,5,1)
    u = linear(cols,z)^8^seed^mul(z&3,(z>>2)&3)^(mul((z>>4)&3,z>>6)<<2)
    if kind==11:
        u = (u&3) | (sq(u>>2)<<2)
    return u,1^((z>>6)^(z>>7))&1


def basis(k):
    if k<5:
        return [weights(k,t,sq(t)) for t in range(4)]
    return [weights(k,*row) for row in ((1,0,0),(0,1,0),(0,0,1))]


def census_gates():
    coverage = Counter()
    for kind in range(12):
        constants=gate(kind,0,0)[0]
        cols=[gate(kind,0,1<<j)[0]^constants for j in range(8)]
        roots = []
        for seed,z in product(range(2),range(256)):
            left,bit = gate(kind,seed,z)
            prod = mul(z&3,(z>>2)&3)^(mul((z>>4)&3,z>>6)<<2)
            assert left==prod^linear(cols,z)^gate(kind,seed,0)[0]
            if not left and bit:
                assert seed==1
                roots.append(z)
        assert len(roots)==(14 if kind<10 else 8)
        if kind==10:
            assert roots==[9,11,57,59,220,223,252,255]
        seen = []
        for h,k in product(range(7),repeat=2):
            if any(parity_sum(roots,(a,b)) for a,b in product(basis(h),basis(k))):
                coverage[h,k]+=1
                seen.append((h,k))
        assert seen and len(seen)<49
        # Column span is checked, including conjugate and mixed classes.
        expected = ([(kind,j) for j in range(7)] if kind<5 else
                    [(j,kind-5) for j in range(7)] if kind<10 else
                    [(5,5),(6,6)] if kind==10 else [(5,6),(6,5)])
        assert all(pair not in seen for pair in expected)
        print("type",kind,"roots",len(roots),"visible classes",len(seen))
    assert len(coverage)==49 and max(coverage.values())<=11
    print("coverage across 12 types",Counter(coverage.values()))


if __name__=="__main__":
    assert all(F.mul(i,j)==mul(i,j) for i,j in product(range(4),repeat=2))
    census()
    original()
    census_gates()
