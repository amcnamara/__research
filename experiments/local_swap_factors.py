"""Check succinct degree-two SWAP factors and the pinned modular chain."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product


def graph_factors(R, n, m):
    X = [{y for i,y in R if i == x} for x in range(n)]
    Y = [{x for x,j in R if j == y} for y in range(m)]
    assert max(map(len, X+Y), default=0) <= 2
    bound = max((len(X[x])+len(Y[y])-1 for x,y in R), default=0)
    square = {xy for xy in R if len(X[xy[0]]) == 2 and
              len(Y[xy[1]] & Y[next(iter(X[xy[0]]-{xy[1]}))]) == 2}
    r = max(bound, 4 if square else 0)

    def unit(k):
        return tuple(int(i == k) for i in range(r))

    def other_left(x, y):
        return next(iter(Y[y]-{x}), n+y)

    F, G = {}, {}
    for x,y in R:
        if (x,y) in square:
            i, j = sorted(Y[y]).index(x), sorted(X[x]).index(y)
            F[x,y] = G[x,y] = unit(2*i+j)
        elif r <= 2:
            color = max(sorted(X[x]).index(y), sorted(Y[y]).index(x))
            F[x,y] = G[x,y] = unit(color)
        else:
            alt = next(iter(X[x]-{y}), None)
            t = other_left(x, alt) if alt is not None else n+m+x
            q = other_left(x, y)
            denom = (q-x)*(q-t)
            assert denom
            F[x,y] = tuple(Fraction(a,denom) for a in (x*t,-x-t,1)) + (0,)*(r-3)
            G[x,y] = (1,q,q*q) + (0,)*(r-3)
    checks = 0
    for x,y in R:
        for w in Y[y]:
            for z in X[x]:
                assert sum(a*b for a,b in zip(F[x,z], G[w,y])) == int(w==x and z==y)
                checks += 1
    return r, checks


def all_small():
    hist = defaultdict(int)
    checks = 0
    n, m = 3, 4
    for mask in range(1 << (n*m)):
        es = {(x,y) for x,y in product(range(n),range(m)) if mask >> (x*m+y) & 1}
        if any(sum(i==x for i,y in es)>2 for x in range(n)):
            continue
        if any(sum(j==y for x,j in es)>2 for y in range(m)):
            continue
        r, t = graph_factors(es, n, m)
        hist[r] += 1
        checks += t
    return dict(sorted(hist.items())), checks


def counted_chain(weights):
    N = 1 << ((2*sum(weights)).bit_length())
    path = [1]+[0]*(N-1)
    for w in weights:
        es = {(i,j) for i in range(N) for j in (i,(i+w)%N)}
        r,_ = graph_factors(es, N, N)
        assert r == 3
        path = [count+path[(j-w)%N] for j,count in enumerate(path)]
    expected = [0]*N
    for chosen in product((0,1), repeat=len(weights)):
        expected[sum(w*b for w,b in zip(weights,chosen))] += 1
    assert path == expected
    return N


def subset_numbers(n, clauses):
    target = sum(10**i for i in range(n)) + 4*sum(10**(n+j) for j in range(len(clauses)))
    weights = []
    for v in range(1,n+1):
        for sign in (1,-1):
            weights.append(10**(v-1)+sum(c.count(sign*v)*10**(n+j) for j,c in enumerate(clauses)))
    for j in range(len(clauses)):
        weights.extend([10**(n+j), 2*10**(n+j)])
    count = sum(sum(b*w for b,w in zip(bits,weights))==target
                for bits in product((0,1), repeat=len(weights)))
    brute = sum(all(any(x[abs(v)-1] == (v>0) for v in c) for c in clauses)
                for x in product((0,1), repeat=n))
    assert count == brute
    return count


if __name__ == "__main__":
    print("degree-two graphs by rank and tested promised entries:", all_small())
    print("modular chain state-space sizes:", [counted_chain(w) for w in ([1,3,4],[2,2,3],[5,7,8])])
    print("decimal subset counts:", [subset_numbers(n,c) for n,c in
                                    [(1,[(1,)]),(1,[(1,),(-1,)]),(2,[(1,2)]),
                                     (3,[(1,2,3),(-1,2),(-2,-3)])]])
