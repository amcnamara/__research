"""Degree ten at distance eight. Count distinct active flags after all identifications."""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import prod

from eight_layers_of_weighted_flags_at_the_two_route_prism_marker import active_graph
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors
from two_arms_before_an_unrestricted_prism_bank import Comparison,bounded_region,guarded_coin


LIMIT = 750555


def exceptional_flags(f):
    """A singleton name reached by many paths contributes one, never its path count."""
    w,adj = active_graph(f)
    ports,_ = f.tables[f.at]
    ball = bounded_region(w,adj,ports,8,10)
    return frozenset(x for x in ball if len(adj[x])==10)


def acquired(received):
    # Retain the existing signed coin on easy, forced and private rotations.
    bound,coin = guarded_coin(received,8,10,prefer_unit=True)
    seen = frozenset()
    if bound.kind=="00" and all(bound.activity):
        seen = exceptional_flags(RotationFactors(received.triples,received.marker))
    if coin.error>=F(1,4):
        if len(seen)<=LIMIT:
            raise ArithmeticError("width violates the distinct-name certificate")
        raise ValueError("not certified at this exception count")
    return seen,bound,coin


def sample(reader,pins,pairs,tap,rng):
    return acquired(ReceivedJoin(reader,pins,pairs,tap))[2].draw(rng)


def groups(height,ordinary):
    """Five child counts. Distribute whole groups and put any remainder in one child."""
    if height<=0 or not 0<=ordinary<=5**height:
        raise ValueError("bad height or count")
    step = 5**(height//2)
    groups,rem = divmod(ordinary,step)
    base,res = divmod(groups,5)
    row = tuple((base+(i<res))*step+(rem if i==res else 0) for i in range(5))
    assert sum(row)==ordinary and max(row)<=5**(height-1)
    return row


@lru_cache(None)
def totals(h,ordinary):
    if not h:
        if ordinary not in (0,1):
            raise ValueError("not a terminal type")
        return 1<<(9-ordinary),1
    children = [totals(h-1,j) for j in groups(h,ordinary)]
    return prod(x+y for x,y in children),prod(x for x,_ in children)


@dataclass(frozen=True)
class Mixed:
    """Same terminal placement on both sides, indexed only by the five-way path."""
    ordinary: int = 15347

    def leaves(self,h,b):
        if b!=5 or not 0<=self.ordinary<=5**h:
            raise ValueError("invalid five-child placement")
        return 9*5**h-self.ordinary

    def counts(self,h,b):
        self.leaves(h,b)
        return totals(h,self.ordinary)

    def children(self,path):
        c = self.ordinary
        for i,j in enumerate(path):
            c = groups(len(path)-i,c)[j]
        return 9-c


def lower_comparison():
    """Invoke .estimate on the result, supplying the alleged quarter-error sampler."""
    return Comparison(8,F(1,1<<34),10,Mixed())
