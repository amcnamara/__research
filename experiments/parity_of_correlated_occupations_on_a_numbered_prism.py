"""Bound one XOR of named exterior bits after recovering unit occupations on each shore."""

from fractions import Fraction as F
from itertools import product

import networkx as nx

from absorbing_incidence_weights_on_measured_prism_pairs import AbsorbedShore
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from perfect_matchings_in_received_exact_one_prism_ports import ReceivedMatchingReference


def affine_mark(shore, mask, rhs):
    """Compute the physical XOR on the ground state, or reject an unresolved private bit."""
    rhs ^= (mask & shore.old).bit_count() % 2
    marked = set()
    for j, table in enumerate(shore.tables):
        local = (mask >> (shore.n+12*j)) & 4095
        if not local:
            continue
        for bits in product(range(2), repeat=1+len(table.roots)):
            if all((bits[0]+sum(a*b for a,b in zip(bits[1:],key,strict=True)))%2
                   == (local & fill).bit_count()%2
                   for key,words in table.words.items() for fill in words):
                rhs ^= bits[0]
                marked.symmetric_difference_update(r for r,b in zip(table.roots,bits[1:],strict=True) if b)
                break
        else:
            raise ValueError("no affine readout on the port table")
    index = {v:i for i,v in enumerate(shore.roots)}
    if not marked <= index.keys():
        raise ValueError("parity still uses a private root")
    return frozenset(index[v] for v in marked), rhs ^ (sum(shore.frame[v] for v in marked)%2)


def odds(graph, v, deleted, depth):
    """Occupancy odds at v, deleting earlier neighbors at each ordered product."""
    neighbors = sorted(set(graph[v])-deleted)
    if depth == 0:
        return F(1,2**len(neighbors)), F(1)
    lo = hi = F(1)
    removed = deleted | {v}
    for w in neighbors:
        a,b = odds(graph,w,removed,depth-1)
        lo /= 1+b
        hi /= 1+a
        removed = removed | {w}
    return lo,hi


def flipped(interval, bit):
    lo,hi = interval
    return (1-hi,1-lo) if bit else (lo,hi)


def connected_bounds(graph, marks):
    """Lower and upper probabilities of odd parity. The large-support bound uses graph distance."""
    if not marks:
        return F(0),F(0)
    if not any(marks.intersection(graph[v]) for v in marks):
        return F(1,65),F(1,2)
    used = set()
    packed = 0
    for v in sorted(marks):
        closed = set(graph[v]) | {v}
        if used.isdisjoint(closed):
            used.update(closed)
            packed += 1
    bias = F(63,65)**packed
    if packed >= 23:
        return (1-bias)/2,(1+bias)/2
    if all(len(marks.intersection(graph[v])) == len(marks)-1 for v in marks):
        terms = [odds(graph,v,marks-{v},12) for v in marks]
        return tuple(t/(1+t) for t in map(sum,zip(*terms)))
    if len(marks)==3:
        centers=[v for v in marks if len(marks.intersection(graph[v]))==2]
        if centers:
            v, = centers
            a,b=odds(graph,v,marks-{v},12)
            return (a+F(1,16))/(a+F(35,32)),(b+F(64,63))/(b+F(128,63))
    return (1-bias)/2,(1+bias)/2


def bounds(graph, marks):
    """Multiply the bias intervals only across different components of the full graph."""
    if len(marks)>=23:
        preliminary=connected_bounds(graph,marks)
        if preliminary[1]-preliminary[0]<=F(999,2000):
            return preliminary
    low=high=F(1)
    for component in nx.connected_components(graph):
        here=marks.intersection(component)
        if here:
            a,b=connected_bounds(graph,here)
            candidates=[x*(1-2*y) for x in (low,high) for y in (a,b)]
            low,high=min(candidates),max(candidates)
    return (1-high)/2,(1-low)/2


class MarkedShore(AbsorbedShore):
    def __init__(self,law,old,logical):
        super().__init__(law,old,logical,opposed_only=True,prepare_draw=False)
        if any(a!=1 for a in self.activity) or any(d>6 for _,d in self.graph.degree()):
            raise ValueError("need unit weights and degree at most six")


class ParityReference(ReceivedMatchingReference):
    shore_type = MarkedShore

    def __init__(self,reader,pins,observations,*,weight=None):
        self.native = reader.native
        self.observed = tuple(observations)
        super().__init__(reader,pins,self.observed,weight=weight)

    def inspect(self,sites,*,price=True):
        """Each triple is (mark set, constant, ground interval). None denotes a free fair bit."""
        try:
            refined = NamedParityFiber(self.native,self.ref,self.observed+((tuple(sites),0),))
        except ValueError as exc:
            if str(exc)!="the measured parities contradict the observed frame":
                raise
            return [(frozenset(),1,(F(1),F(1)))]
        if refined.lift_count*2 == self.fiber.lift_count:
            return [(None,0,(F(1,2),F(1,2)))]
        if refined.logical == self.fiber.logical:
            return [(frozenset(),0,(F(0),F(0)))]
        (_,mask,rhs), = set(refined.logical)-set(self.fiber.logical)
        out=[]
        for shore in self.shores:
            marks,c = affine_mark(shore,mask,rhs)
            out.append((marks,c,flipped(bounds(shore.graph,marks),c) if price else None))
        return out

    def probability(self,sites):
        records = self.inspect(sites)
        lo = min(r[2][0] for r in records)
        hi = max(r[2][1] for r in records)
        if hi-lo+2*self.fiber.logical_count*self.law.q > F(1,2):
            raise ValueError("cannot certify a common quarter prediction")
        return (lo+hi)/2

    def coin(self,sites,rng):
        p = self.probability(sites)
        return rng.randrange(p.denominator) < p.numerator
