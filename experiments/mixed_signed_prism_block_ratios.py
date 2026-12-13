"""Weighted pair tables after summing private exact-one ports. All values are exact rationals."""

from fractions import Fraction as F
from math import prod


ALIGNED = (2,1,1,1)
OPPOSITE = (2,1,1,0)


def ratio_budget(n, epsilon):
    """Each conditional error is at most 2^(-L/2), so the sum is at most epsilon."""
    epsilon = F(epsilon)
    if n < 0 or not 0 < epsilon <= 1:
        raise ValueError("positive precision at most one required")
    k = max(1, -((-n*epsilon.denominator)//epsilon.numerator))
    return 2*(k-1).bit_length()


def prepare_tables(weights, edges, pins=()):
    """Return the all-vacant weight, activities and directed edge tables with supplied pins removed.

    Vertices are arbitrary hashable labels. A table is in row-major order on the two given
    endpoints. Non-loop tables use a common orientation at every vertex. Parallel entries
    can be submitted separately, including in reverse order. A zero scalar means empty support.
    """
    pins = dict(pins)
    if not pins.keys() <= weights.keys() or any(x not in (0,1) for x in pins.values()):
        raise ValueError("unknown or invalid pin")
    unary = {v: tuple(map(F,w)) for v,w in weights.items()}
    if any(min(w0,w1)<0 for w0,w1 in unary.values()):
        raise ValueError("negative vertex weight")
    pairs = {v:{} for v in unary}
    for u,v,table in edges:
        if u not in unary or v not in unary:
            raise ValueError("edge has unknown site")
        a,b,c,d = map(F,table)
        if min(a,b,c,d)<0:
            raise ValueError("negative pair weight")
        if u == v:
            w0,w1 = unary[u]
            unary[u] = w0*a,w1*d
        elif u in pins and v in pins:
            factor = (a,b,c,d)[2*pins[u]+pins[v]]
            unary[u] = tuple(t*factor for t in unary[u])
        elif u in pins or v in pins:
            if v in pins:
                u,v,b,c = v,u,c,b
            w0,w1 = unary[v]
            unary[v] = (w0*c,w1*d) if pins[u] else (w0*a,w1*b)
        else:
            t = pairs[u].get(v,(1,1,1,1))
            a,b,c,d = a*t[0], b*t[1], c*t[2], d*t[3]
            pairs[u][v] = (a,b,c,d)
            pairs[v][u] = (a,c,b,d)
    constant = prod((unary[v][bit] for v,bit in pins.items()),start=F(1))
    active = {}
    for v in tuple(pairs):
        if v in pins:
            del pairs[v]
            continue
        w0,w1 = unary[v]
        if w1 > w0:
            raise ValueError("residual activity exceeds one")
        constant *= w0
        active[v] = w1/w0 if w0 else F(0)
        for a,b,c,d in pairs[v].values():
            if not (min(b,c)>0 and 2*max(b,c) <= a and d <= min(b,c)):
                raise ValueError("unbalanced residual table")
    # Each undirected pair has two directed copies. Charge its 00 weight once.
    seen = set()
    for u,neighbors in pairs.items():
        constant *= prod(t[0] for v,t in neighbors.items() if v not in seen)
        seen.add(u)
    return constant, active, pairs


def ratio(v,active,pairs,levels,stats=None):
    """Approximate occupied/vacant mass at v, using a telescoping sequence of hybrid unaries."""
    if stats is not None:
        stats[0] += 1
    value = active[v]
    if not value:
        return F(0)
    incident = [(u,t) for u,t in pairs[v].items() if u in active]
    degree = len(incident)
    if not degree:
        return value
    if levels <= 0 or (1 << levels)*4**degree <= 9**degree:
        return F(0)
    # Every hybrid multiplier is at most one. Hence each child ratio is at most
    # the unmodified activity and each fractional linear message attains its
    # maximum at one endpoint of that interval.
    if degree > 4:
        upper = value
        for u,(a,b,c,d) in incident:
            upper *= max(c/a,(c+d*active[u])/(a+b*active[u]))
        if upper.numerator**2 * (1 << levels) <= upper.denominator**2:
            return F(0)
    child = levels-max(1,(degree-1).bit_length())
    hybrid = active.copy()
    del hybrid[v]
    for u,(a,b,c,d) in incident:
        hybrid[u] = active[u]*b/a
    for u,(a,b,c,d) in incident:
        hybrid[u] = active[u]
        r = ratio(u,hybrid,pairs,child,stats)
        value *= (c+d*r)/(a+b*r)
        hybrid[u] = active[u]*d/c
    return value


def condition(v,bit,active,pairs):
    """Remove v in place, returning the scale change in the all-vacant weight."""
    if bit not in (0,1):
        raise ValueError("invalid value")
    scale = active.pop(v)
    if not bit:
        scale = F(1)
    for u,(a,b,c,d) in pairs[v].items():
        if u in active:
            if bit:
                scale *= c/a
                active[u] *= d/c
            else:
                active[u] *= b/a
    return scale


class ProjectedPairLaw:
    """Supplied table law, with arbitrary isolated sites and pins. No host parsing here."""

    def __init__(self, weights, edges, pins=()):
        self.pins = dict(pins)
        self.scale,self.active,self.pairs = prepare_tables(weights,edges,self.pins)

    def partition(self,epsilon,stats=None):
        """Relative error at most epsilon by summing log errors to at most epsilon/2."""
        value = self.scale
        if not value:
            return value
        if not 0 < epsilon <= 1:
            raise ValueError("invalid precision")
        levels = ratio_budget(len(self.active),F(epsilon)/2)
        active = self.active.copy()
        for v in self.active:
            value *= 1+ratio(v,active,self.pairs,levels,stats)
            condition(v,0,active,self.pairs)
        return value

    def draw(self,rng,epsilon,stats=None):
        """Sample a legal word to TV epsilon with a fixed number of fair bits per site."""
        if not self.scale:
            raise ValueError("pins leave no filling")
        if not 0 < epsilon <= 1:
            raise ValueError("invalid precision")
        levels = ratio_budget(len(self.active),F(epsilon)/2)
        tape = 1 << (levels//2)
        word = self.pins.copy()
        active = self.active.copy()
        for v in self.active:
            r = ratio(v,active,self.pairs,levels,stats)
            threshold = tape*r.numerator//(r.numerator+r.denominator)
            bit = int(rng.getrandbits(levels//2) < threshold)
            if not condition(v,bit,active,self.pairs):
                raise ArithmeticError("rounded draw left the support")
            word[v] = bit
        return word
