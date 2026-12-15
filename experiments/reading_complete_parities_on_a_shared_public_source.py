"""Shared-payload tests of the filtered basis for complete public readings.

We compute both the cumulative dimensions of the joint calculation and
the whole kernel induced on the extra names after embedding. The leading
directions in the hostile control have unchanged ordinary matrix rank.
"""
from itertools import combinations

from reading_a_surviving_bit_by_splitting_public_multiplication_maps import (
    Closure, combine, support)
from recovering_a_witness_from_an_unsigned_public_duration import ok
from separating_two_public_words_by_one_affine_response import make_pair, parity
from testing_the_rank_profile_of_a_signed_power_mask import (
    cell_layout, rank, words)


def pc(n, source, rows=(), cap=3):
    c = Closure(n,cap)
    for clause in source:
        c.add(c.failure(clause))
    for row in rows:
        c.add(row)
    return c


def convolution(left, right):
    """Input and output are cumulative dimensions at each cutoff."""
    assert len(left)==len(right)
    return tuple(sum((left[j]-(left[j-1] if j else 0))*right[i-j]
                     for j in range(i+1)) for i in range(len(left)))


def quotient_dim(dims, weight):
    a = list(dims)
    for k in weight:
        for i in range(k,len(a)):
            a[i] -= a[i-k]
    return tuple(a)


def port_check(main, side, images, free):
    # Each "image" is a binary polynomial in main. The reduced columns
    # must have both the dependencies and the ranks they have on side.
    assert main.dims() == convolution(free,side.dims())
    mapped = []
    for m in side.monos:
        p = 1
        for j in support(m):
            product = 0
            for i in support(images[j]):
                y = p
                for v in support(main.monos[i]):
                    y = main.mul(y,v)
                product ^= y
            p = product
        mapped.append(main.reduce(p))
    for p in side.pivots.values():
        assert combine(p,mapped) == 0
    assert tuple(rank(mapped[:e]) for e in side.ends)==side.dims()
    return len(mapped)


H = (0,1,2,4)
E = (2,4,0,1)


def readings(bits, matching=E):
    return [(2 << (2*h)) | (2 << (2*e+1)) | ((bits>>i)&1)
            for i,(h,e) in enumerate(zip(H,matching,strict=True))]


def translated_pair(z, source):
    rows = readings(z)
    p = make_pair(12,source,rows[:2],rows[2:])
    # Every dot uses two raw names, hence just one fresh bit. Deleting
    # those four definitions and the source gives the independent side.
    def shift(v):
        return (abs(v)-12)*(1 if v>0 else -1)
    side = [tuple(map(shift,c)) for c in p.rows if min(map(abs,c))>12]
    # Two short AND requirements use both polarities of position one.
    # Keep the real clauses on the left and their sums on the right.
    narrow = set()
    for c in p.rows:
        if sorted(map(abs,c))[0]<=12<sorted(map(abs,c))[1]:
            assert abs(c[0])==1 and (-c[0],*c[1:]) in p.rows
            narrow.add(tuple(map(shift,c[1:])))
    assert p.size==25 and len(side)+len(source)+16+2*len(narrow)==len(p.rows)
    side.extend(sorted(narrow))
    return p,side


def test_pair():
    checks = names = 0
    for x in (0,1261):
        source = cell_layout(2,x)
        assert words(12,source)==[x]
        base = pc(12,source).dims()
        free = quotient_dim(base,[1]*4)
        assert free==(1,9,37,71)
        adverse = set()
        for z in range(16):
            # Eliminate all four readings. The original rank-four matching
            # and its hostile permutation carry the very same row weights.
            u, v = readings(z), readings(z,H)
            assert rank([r>>1 for r in u])==rank([r>>1 for r in v])==4
            assert pc(12,source,u).dims()==free
            adverse.add(pc(12,source,v).dims())
            pair,side = translated_pair(z,source)
            raw = sum(parity((2*x+1)&r)<<i for i,r in enumerate(u))
            hit = {t for t in range(4) if ok(pair.rows,pair.extend(x,t))}
            a,b = raw&3,raw>>2
            assert hit=={a,b^(a==b)}
            # The tag, all readings (including repair), two disagreeing
            # tag answers, and the whole unconstrained calculation.
            probes = [(),(2,),(3,),(6,),(7,)]
            for m in (3,5,9,11):
                probes.append(((2 << m)^8,(4 << m)^2^1))
            for probe in probes:
                big = pc(25,pair.rows,[(r&1)^((r&~1)<<12) for r in probe])
                external = pc(13,side,probe)
                if not probe:
                    assert big.dims() == (1,16,113,456)
                # An extra index here must remain within the side.
                names += port_check(big,external,[2 << j for j in range(12,25)],free)
                checks += 1
        assert len(adverse)>1 and (0,0,0,0) in adverse
        print("payload",x,base,"ports fixed",free,"hostile",sorted(adverse))
    print("shared gates",checks,"side columns",names)


class Weighted(Closure):
    """Independent squarefree closure on ports of possibly unequal costs."""
    def __init__(self, weight, cap):
        self.n,self.d = len(weight),cap
        deg = lambda m: sum(weight[i] for i in support(m))
        self.monos = sorted((sum(1 << j for j in js)
                             for k in range(min(self.n,cap)+1)
                             for js in combinations(range(self.n),k)
                             if sum(weight[j] for j in js)<=cap),key=lambda x:(deg(x),x))
        self.ends = [sum(deg(m)<=i for m in self.monos) for i in range(cap+1)]
        self.location = {m:i for i,m in enumerate(self.monos)}
        self.times = [[self.location[m|(1<<i)] for m in self.monos
                       if deg(m)+weight[i]<=cap] for i in range(self.n)]
        self.pivots = {}

    def add(self,p):
        stack = [p]
        while stack:
            x = stack.pop()
            while x:
                j = x.bit_length()-1
                if j in self.pivots:
                    x ^= self.pivots[j]
                    continue
                self.pivots[j] = x
                stack.extend(self.mul(x,i) for i in range(self.n)
                             if j<len(self.times[i]))
                break


if __name__ == "__main__":
    test_pair()
