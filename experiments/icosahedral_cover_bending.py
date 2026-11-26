"""Check finite-field descent, trace parameters, and the index-five graph of spaces."""

from itertools import product
from random import Random


def mul(a,b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & 64:
            a ^= 67  # z^6+z+1
        b >>= 1
    return result


def power(a,n):
    out = 1
    while n:
        if n & 1:
            out = mul(out,a)
        a = mul(a,a)
        n //= 2
    return out


ONE = (1,0,0,1)


def mm(a,b):
    return tuple(mul(a[2*i],b[j]) ^ mul(a[2*i+1],b[2+j])
                 for i in range(2) for j in range(2))


def mp(a,n):
    out = ONE
    for _ in range(n):
        out = mm(out,a)
    return out


def tr(a):
    return a[0]^a[3]


def inv(a):
    det = mul(a[0],a[3]) ^ mul(a[1],a[2])
    assert det
    return tuple(mul(v,power(det,62)) for v in (a[3],a[1],a[2],a[0]))


def rank(vectors):
    rows = [list(v) for v in vectors]
    row = 0
    for j in range(4):
        pivot = next((i for i in range(row,len(rows)) if rows[i][j]),None)
        if pivot is None:
            continue
        rows[row],rows[pivot] = rows[pivot],rows[row]
        scale = power(rows[row][j],62)
        rows[row] = [mul(x,scale) for x in rows[row]]
        for i in range(row+1,len(rows)):
            c = rows[i][j]
            rows[i] = [x^mul(c,y) for x,y in zip(rows[i],rows[row])]
        row += 1
    return row


def descends(generators, small):
    basis = [ONE]
    for b in basis:
        for x in generators:
            v = mm(b,x)
            if rank(basis+[v]) > len(basis):
                basis.append(v)
    assert len(basis) == 4
    for a,b in product(basis,repeat=2):
        ab = mm(a,b)
        if tr(ab) not in small or any(tr(mm(ab,x)) not in small for x in generators):
            return False
    return True


def graph_rank(full_leaves,cyclic_leaves):
    # Point stabilizer sheets: (123) has three orbits, all of A5 has one.
    edges = [(('center',i),('full',j)) for i in range(3) for j in range(full_leaves)]
    edges.extend((('center',i),('cyclic',i,j))
                 for i in range(3) for j in range(cyclic_leaves))
    vertices={v for edge in edges for v in edge}
    seen={next(iter(vertices))}
    while True:
        enlarged=seen|{v for edge in edges if any(w in seen for w in edge) for v in edge}
        if enlarged==seen:
            break
        seen=enlarged
    assert seen==vertices
    return len(edges)-len(vertices)+1


def main():
    f4 = {u for u in range(64) if power(u,4) == u}
    f8 = {u for u in range(64) if power(u,8) == u}
    assert len(f4)==4 and len(f8)==8 and all(mul(u,power(u,62))==1 for u in range(1,64))
    zeta = next(u for u in sorted(f8) if u not in (0,1))
    t = zeta ^ power(zeta,6)
    z = (0,1,1,t)
    x = (1,t^1,0,1)
    y = mp(z,pow(-3,-1,7))
    meridian = mm(x,mp(y,4))
    assert mp(x,2)==mp(y,7)==mp(meridian,3)==ONE
    assert x!=ONE and y!=ONE and meridian!=ONE and mp(meridian,1)==mp(meridian,(-14)%3)
    assert len({t,power(t,4),power(t,16)})==3
    f4_inputs=[(1,1,0,1),(1,0,1,1)]
    rng=Random(364)
    for _ in range(50):
        while True:
            g=tuple(rng.randrange(64) for _ in range(4))
            if mul(g[0],g[3]) ^ mul(g[1],g[2]):
                break
        def transform(block):
            return [mm(mm(g,v),inv(g)) for v in block]
        assert descends(transform(f4_inputs),f4)
        assert not descends(transform([x,y]),f4)
    # Full closed torus chart, coordinates retrieved by invariant trace words.
    for a in range(1,64):
        d = (a,0,0,1)
        u,v=f4_inputs
        assert tr(mm(v,mm(mm(d,u),inv(d))))==a
        assert tr(mm(u,mm(mm(d,v),inv(d))))==power(a,62)
    for r in range(1,25):
        for c in range(5):
            assert graph_rank(r,c)==2*(r-1)
    print('100 GL2(F64)-conjugated descent decisions; explicit T(2,7) F8 source')
    print('63 torus parameters with both trace inverses; three disjoint Frobenius anchor traces')
    print('120 connected graphs of index-five cover pieces with predicted free-quotient rank')


if __name__ == '__main__':
    main()
