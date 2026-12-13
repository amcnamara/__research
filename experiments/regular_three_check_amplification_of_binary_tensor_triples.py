"""Keep t = size/8 in a cubic binary check matrix using zero-sum triples.

The core handles arbitrary high-degree checks. The additional premise on the
source is homogeneous triples and zero omitted positions on the two fibers
being lifted. The constructor does not receive a solution of either fiber.
"""

from three_sparse_checks_for_affine_prism_disclosure import TernaryLift


def triple_rows(start, k):
    """Expose the first and last x, y and both sockets of the last z."""
    for i in range(k):
        a = start+3*i
        yield a,a+1,a+2
        if i+1 < k:
            yield a+3,a+1,a+2
            yield a,a+4,a+2


def field_triples(q):
    """Triples in a first mode of size q^2, with a linear form on log2(q) bits."""
    if q < 4 or q & (q-1) or q.bit_length()%2 != 1:
        raise ValueError("use a power of four")

    def rot(x):
        z = 0
        for j in range(0,q.bit_length()-1,2):
            a = (x>>j)&1
            b = (x>>(j+1))&1
            z |= (b | ((a^b)<<1)) << j
        return z

    for f in range(1,q):
        g = rot(f)
        h = rot(g)
        assert f^g == h and rot(h) == f
        if f < min(g,h):
            for a in range(q):
                base = a*q**5
                for ij in range(q**4):
                    yield tuple(base + form*q**4 + ij for form in (f,g,h))


class ExactRegular:
    def __init__(self, core: TernaryLift, triples):
        self.c = core
        self.triples = tuple(tuple(group) for group in triples)
        flat = [x for g in self.triples for x in g]
        if (any(len(g) != 3 for g in self.triples) or len(set(flat)) != len(flat)
                or any(i<0 or i>=self.c.size for i in flat)):
            raise ValueError("overlapping or invalid triples")
        self.omitted = sorted(set(range(self.c.size))-set(flat))
        self.marker = core.base
        m = len(core.core)
        n = core.unpadded
        degree = bytearray(n)
        for row in core.core:
            assert 1 <= len(row) <= 3
            for j in row:
                degree[j] += 1
        self.degree = degree
        assert max(degree) <= 3 and all(degree[i*core.rep]<3 for i in flat)
        self.groups = 2*m+n-sum(degree)+len(self.triples)
        self.fixed = 2*n+5*self.groups
        b = self.c.size
        self.k = max(2,(128*self.fixed+b-1)//b)
        self.size = self.k*b+8*self.fixed
        self.t = self.size//8
        self.ones = core.ones+tuple(m+i for i in core.ones)
        self.finish = self.fixed+3*self.k*len(self.triples)
        assert self.size-self.finish == 7*self.fixed+len(self.omitted)*self.k >= 3

    def rows(self):
        n = self.c.unpadded
        taps = iter(2*n+5*i+j for i in range(self.groups) for j in range(3))
        for shift in (0,n):
            for row in self.c.core:
                yield tuple(a+shift for a in row)+tuple(next(taps) for _ in range(3-len(row)))
        endpoints = {}
        for i,(x,y,z) in enumerate(self.triples):
            a = self.fixed+3*self.k*i
            last = a+3*(self.k-1)
            endpoints[x*self.c.rep] = (a,last)
            endpoints[y*self.c.rep] = (a+1,last+1)
            endpoints[z*self.c.rep] = (last+2,last+2)
        for j,d in enumerate(self.degree):
            for u in range(3-d):
                if j in endpoints and u==0:
                    l,r = endpoints[j]
                    yield (j,l,next(taps))
                    yield (n+j,r,next(taps))
                else:
                    yield (j,n+j,next(taps))
        assert next(taps,None) is None
        for a in range(2*n,self.fixed,5):
            u,v = a+3,a+4
            yield a,u,v
            yield a+1,u,v
            yield a+2,u,v
            yield a,a+1,a+2
        for i in range(len(self.triples)):
            yield from triple_rows(self.fixed+3*self.k*i,self.k)
        d = self.size-self.finish
        for j in range(d):
            yield tuple(self.finish+(j+i)%d for i in range(3))

    def lift(self, x):
        """Witness map on the promised homogeneous support, including both syndromes."""
        if any((x>>j)&1 for j in self.omitted):
            raise ValueError("a purported zero position is active")
        base = self.c.source_lift(x)
        z = base+base+bytearray(self.size-2*len(base))
        for i,group in enumerate(self.triples):
            term = bytes((x>>j)&1 for j in group)
            if sum(term)%2:
                raise ValueError("nonzero triple sum")
            a = self.fixed+3*self.k*i
            z[a:a+3*self.k] = term*self.k
        return z
