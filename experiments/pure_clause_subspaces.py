"""Exact ray arithmetic and Boolean controls for one-qubit purification."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import cos, pi, sin, sqrt

# An ordered pair (a,b) represents a+b sqrt(2).
ZERO = (0, 0)
ONE = (1, 0)
E = (ZERO, ZERO, ONE)


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def scale(a, x):
    return a*x[0], a*x[1]


def mul(x, y):
    return x[0]*y[0]+2*x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def vsum(xs):
    out = ZERO
    for x in xs:
        out = add(out, x)
    return out


def dot(v, w):
    return vsum(mul(x, y) for x,y in zip(v,w))


def addvec(v, w):
    return tuple(add(x,y) for x,y in zip(v,w))


def rays():
    coords = set()
    for base in ((0,0,1), (0,1,1), (0,1,2), (1,1,2)):
        for p in set(permutations(base)):
            for s in product((-1,1),repeat=3):
                v = tuple(a*b for a,b in zip(p,s))
                if next(t for t in v if t) > 0:
                    coords.add(v)
    return [tuple((a,0) if abs(a)<2 else (0,a//2) for a in v) for v in sorted(coords)]


def catalogue():
    v = rays()
    pairs = {(i,j) for i,j in combinations(range(len(v)),2) if dot(v[i],v[j])==ZERO}
    triads = [t for t in combinations(range(len(v)),3) if set(combinations(t,2)) <= pairs]
    assert (len(v),len(pairs),len(triads))==(33,72,16)
    return v, sorted(pairs), triads


def uncolorable(pairs, triads):
    tested = 0
    def search(values):
        nonlocal tested
        tested += 1
        while True:
            more = dict(values)
            for a,b in pairs:
                if values.get(a)==1:
                    if more.get(b)==1: return False
                    more[b]=0
                if values.get(b)==1:
                    if more.get(a)==1: return False
                    more[a]=0
            for t in triads:
                free=[i for i in t if more.get(i)!=0]
                if not free: return False
                if len(free)==1: more[free[0]]=1
            if more==values: break
            values=more
        if len(values)==33: return True
        v=next(i for i in range(33) if i not in values)
        return any(search({**values,v:x}) for x in (0,1))
    assert not search({})
    return tested


def verify_frame(v, pairs, triads):
    events = []
    for r in v:
        norm,irr = dot(r,r)
        assert not irr
        events.append(tuple(scale(Fraction(1,norm),mul(x,r[2])) for x in r))
    def sign(a):
        return addvec(E,tuple(scale(-2,x) for x in a))
    def sum_gate(a,b):
        c=addvec(a,b)
        assert dot(a,b)==ZERO
        assert addvec(sign(a),sign(b))==addvec(sign(c),E)
        assert dot(sign(c),sign(c))==ONE
        return c
    for i,j in pairs:
        sum_gate(events[i],events[j])
    for i,j,l in triads:
        assert sum_gate(sum_gate(events[i],events[j]),events[l])==E
    return [sign(a) for a in events]


def planar_gate_checks():
    n=20
    phases=[complex(cos(2*pi*j/n),sin(2*pi*j/n)) for j in range(n)]
    pairs=[]
    for i,j in combinations(range(n+1),2):
        a,b=i,j-1
        sums=tuple((1 if cos(2*pi*(a-t-0.25)/n)>0 else -1)
                   +(1 if cos(2*pi*(b-t-0.25)/n)>0 else -1) for t in range(n))
        pairs.append(((phases[a]+phases[b])/2,sums))
    cases=0
    for i,(p,x) in enumerate(pairs):
        for q,y in pairs[:i+1]:
            # Grid phases and antipodally even grid of test directions ensure
            # the fraction of differing intervals is the continuous probability.
            fail=sum(a!=b for a,b in zip(x,y))/n
            assert fail<=4*sqrt(abs(p-q))+1e-10
            cases+=1
    return cases


def raw_flags():
    total=0
    for pattern,forbidden in product(range(8),repeat=2):
        flags=[int(i==pattern) for i in range(8)]
        sums = [flags]+[[flags[i] for i in range(8) if i>>j&1] for j in range(3)]
        assert [sum(xs) for xs in sums] == [1]+[(pattern>>j)&1 for j in range(3)]
        assert sum(len(xs)-1 for xs in sums)==16
        assert flags[forbidden]==int(forbidden==pattern)
        total+=1
    return total


if __name__=='__main__':
    vectors,pairs,triads=catalogue()
    signs=verify_frame(vectors,pairs,triads)
    assert all(dot(s,s)==ONE for s in signs)
    print('Rays, orthogonal pairs, triads, exhaustive search nodes:',
          len(vectors),len(pairs),len(triads),uncolorable(pairs,triads))
    print('Raw flag controls and planar rounding comparisons:',raw_flags(),planar_gate_checks())
