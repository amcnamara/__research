"""Exact local extrema for the named zero probability on positive ternary paths."""
from fractions import Fraction
from itertools import product
import sys

A = 341
fields = [(1,1,1), (1,2,2)]


def messages(field_word, demand_at, left):
    """Boundary-to-center messages; all centers still lack their own unary."""
    vectors = {(1,1,1)}
    for j, index in enumerate(field_word):
        d = int(j == demand_at)
        nxt = set()
        for vec in vectors:
            weights = tuple(a*b for a,b in zip(fields[index],vec))
            baseline = A * sum(weights)
            if left:
                nxt.add((baseline+weights[d],)*3)
                nxt.add(tuple(baseline+weights[(d+t)%3] for t in range(3)))
            else:
                nxt.add(tuple(baseline+(sum(weights) if s == d else 0) for s in range(3)))
                nxt.add(tuple(baseline+weights[(s-d)%3] for s in range(3)))
        vectors = nxt
    return vectors


def extrema(radius):
    patterns = list(product(range(2),repeat=radius))
    left = {(p,d): messages(p,d,True) for p in patterns for d in range(-1,radius)}
    right = {(p,d): messages(p,d,False) for p in patterns for d in range(-1,radius)}
    best = Fraction(0)
    arg = None
    for (p,dl), lv in left.items():
        for (w,dr), rv in right.items():
            if dl >= 0 and dr >= 0:
                continue
            for h in fields:
                lo_u, lo_v, hi_u, hi_v = 1,1,0,1
                for a in lv:
                    for b in rv:
                        u = h[0]*a[0]*b[0]
                        v = u + h[1]*a[1]*b[1] + h[2]*a[2]*b[2]
                        if u*lo_v < lo_u*v:
                            lo_u,lo_v = u,v
                        if u*hi_v > hi_u*v:
                            hi_u,hi_v = u,v
                spread = (Fraction(hi_u,hi_v)-Fraction(lo_u,lo_v))/2
                if spread > best:
                    best = spread
                    arg = (p,dl,h,w,dr)
    return best,arg


if __name__ == '__main__':
    radius = int(sys.argv[1]) if len(sys.argv)>1 else 3
    bound,pattern = extrema(radius)
    eta = Fraction((A+1)**2,A*A)-1
    error = 2*eta**radius
    print(f'radius {radius}: half-spread {bound}, maximizer {pattern}')
    print(f'limiting threshold in [{float(bound-error):.12f}, {float(bound+error):.12f}]')
