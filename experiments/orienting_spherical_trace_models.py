"""Exact pinching, orientation and nontracial projection controls."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product

I = ((1,0),(0,1))
Z = ((0,0),(0,0))


def scaled(a, c):
    return tuple(tuple(c*x for x in row) for row in a)


def add(a, b, scale=1):
    return tuple(tuple(x+scale*y for x,y in zip(row,col)) for row,col in zip(a,b))


def multiply(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*b)) for row in a)


def tr(a):
    return sum(a[j][j] for j in range(len(a)))/F(len(a))


def tr_square(a):
    return sum(x*x for row in a for x in row)/F(len(a))


def rank_one(v):
    return tuple(tuple(F(x*y,sum(z*z for z in v)) for x in v) for y in v)


projections = [Z,I]+[rank_one(v) for v in ((1,0),(0,1),(4,3),(4,-3),(1,1),(1,-1))]


def partitions():
    checked = 0
    ratio = 0
    for s in range(1,6):
        for indices in combinations_with_replacement(range(len(projections)),s):
            proj = [projections[i] for i in indices]
            total = Z
            for q in proj:
                total = add(total,q)
            err = tr_square(add(total,I,-1))
            overlap = sum(tr(multiply(a,b)) for j,a in enumerate(proj) for l,b in enumerate(proj) if j!=l)
            assert overlap <= (s+1)*err
            if err:
                ratio=max(ratio,overlap/err)
            checked += 1
    assert ratio > 2
    return checked,ratio


def orientation():
    signs = [add(I,p,-2) for p in projections]
    checked = 0
    for origin in signs[2:]:
        for si,sj in product(signs,repeat=2):
            beta = max(tr_square(add(multiply(origin,a),multiply(a,origin),-1))/4 for a in (si,sj))
            rounded = []
            for a in si,sj:
                r = multiply(origin,a)
                if a in (I,scaled(I,-1)):
                    rounded.append(r)
                else:
                    # Re of the product of two line reflections is scalar.
                    assert r[0][0]==r[1][1] and r[0][1]==-r[1][0]
                    rounded.append(scaled(I,1 if tr(r)>=0 else -1))
            lhs = abs(tr(multiply(*rounded))-tr(multiply(si,sj)))
            assert lhs <= 3*beta
            checked += 1
    return checked


def pure_state():
    # The vectors are characteristic functions of events on four fair atoms.
    # Squaring their ordinary normalized Euclidean distance gives a cut table.
    n = 4
    one = tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
    zero = scaled(one,0)
    masks = list(product(range(2),repeat=n))
    proj = {v:(one if all(v) else rank_one(v) if any(v) else zero) for v in masks}
    tested = 0
    for v,w in product(masks,repeat=2):
        difference=add(proj[v],proj[w],-1)
        pure=sum(sum(row)**2 for row in difference)/F(n)
        exact=sum(x!=y for x,y in zip(v,w))/F(n)
        assert pure == exact
        for a in (F(1,128),F(1,7),F(1,2),F(1)):
            mixed=(1-a)*pure+a*tr_square(difference)
            assert abs(mixed-exact)<=a
            tested+=1
    return tested


if __name__=='__main__':
    print('Projection partitions and maximum overlap/residual ratio:', partitions())
    print('Origin products checked after rounding:',orientation())
    print('Regularized pure-state pair tests:',pure_state())
