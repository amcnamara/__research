"""Nonadaptive estimates of log count per vertex from regular, unit contacts.

The returned (a,b) represents log(a)/b. No transcendental comparison
is needed to recover it. The explicit batch is large even at fixed error.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil,prod

from pricing_a_single_silent_rotation_on_seven_regular_conflicts import (
    Query,R,gain,probe,ratio,restore,schedule)


@dataclass(frozen=True)
class Grid:
    size: int
    slack: F|None = None
    batches: int = 1

    def __post_init__(self):
        if self.size<4 or self.batches<=0:
            raise ValueError("invalid comparison grid")

    @property
    def step(self):
        return F(1,2*self.size)

    def experiment(self):
        comparisons = 3*self.size*self.batches
        return schedule(self.step,(64*comparisons).bit_length(),self.slack)

    def thresholds(self):
        return (F(1,2)+F(2*i+1,4*self.size) for i in range(self.size))

    def queries(self,s):
        depth,_,_ = self.experiment()
        for z in self.thresholds():
            yield Query(s,gain(z,self.step),depth)

    def combine(self,votes):
        """One Boolean per threshold. True means that the vacancy lies higher."""
        return restore(F(1,2)+self.step*votes)

    def decode(self,hits):
        _,cut,fresh = self.experiment()
        it = iter(hits)
        def vote():
            w = next(it,None)
            if w is None or not 0<=w<=fresh:
                raise ValueError("expected one valid response per comparison")
            return int(w<cut*fresh)
        estimates = [self.combine(sum(vote() for _ in range(self.size))) for _ in range(3)]
        if next(it,None) is not None:
            raise ValueError("extra response")
        return min(1/R,max(F(1,4),ratio(*estimates)))


def order(g):
    if (not g or g.is_directed() or g.is_multigraph() or any(u==v for u,v in g.edges)
            or any(d!=7 for _,d in g.degree)):
        raise ValueError("need a nonempty simple seven-regular graph")
    return tuple(g.edges)


def ports(g,edges,i):
    h = g.copy()
    h.remove_edges_from(edges[:i])
    x,y = edges[i]
    return probe(h,x,y,False),probe(h,y,x,False),probe(h,x,y,True)


def pressure(g,error,rng,query,*,slack=None):
    """query counts hits after restoring the measured sign, as in estimate.

    All sampled positions, physical programs and trial counts are independent
    of answers. Iterate lazily to avoid retaining the expanded files.
    """
    error = F(error)
    if not 0<error<=1:
        raise ValueError("invalid pressure tolerance")
    edges = order(g)
    n = ceil(1024/error**2)
    grid = Grid(ceil(4096/error),slack,n)
    bits = ceil(100*len(edges)/error).bit_length()
    indices = [rng.getrandbits(bits)%len(edges) for _ in range(n)]
    fresh = grid.experiment()[2]
    def sample(i):
        return grid.decode(query(job,fresh) for s in ports(g,edges,i) for job in grid.queries(s))
    v = prod(sample(i) for i in indices)
    return (1+R**7)**(2*n)*v**7,2*n
