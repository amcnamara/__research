"""Keep j equal to the front order, varying only the disjoint physical observations.

The oracle input always includes the original signed clauses, pins and requested pair.
No promise of an available oracle is made.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import partial
from math import ceil

from bipartite_counts_from_two_ground_shores_of_a_measured_prism import (
    independent_set_print, physical_pins, triangle_rich_cubic,
)
from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import (
    calibration, count_general, invert, rooted_graph, two_layers,
)
from seven_or_eight_matched_layers_at_a_prism_edge import MID, SLACK, attached, fan, fan_counts


FRONT = 976562
BACK = 195312
DENSE = tuple((a,b) for a in range(3) for b in range(3,6))
LIGHT = ((0,1),(0,2),(0,3),(0,4),(1,5))


def append_tiles(graph, end, count, light):
    """Tile zero touches end. Tile hubs use at most four internal and two path edges."""
    if not 0 <= light <= count or end not in graph or graph.degree(end) > 5:
        raise ValueError("invalid tile list or contact")
    g = graph.copy()
    for i in range(count):
        base = len(g)
        g.add_edge(end,base)
        g.add_edges_from((base+u,base+v) for u,v in (LIGHT if i < light else DENSE))
        end = base
    return g


def product(A, B):
    a,b,c,d = A
    e,f,g,h = B
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def advance(state, count, weights):
    """Transfer from the last two contact totals, vacant and taken."""
    if count < 0:
        raise ValueError("negative length")
    a,b = state
    x,y = weights
    matrix = x,x,y,0
    while count:
        if count&1:
            u,v,w,z = matrix
            a,b = u*a+v*b,w*a+z*b
        count >>= 1
        if count:
            matrix = product(matrix,matrix)
    return a,b


def tile_mass(count, light, start=(1,0)):
    return sum(advance(advance(start,light,(24,2)),count-light,(11,4)))


def back_mass(order, odd=False):
    return sum(advance((fan_counts(7,True)[odd],
                        fan_counts(7,False)[odd]-fan_counts(7,True)[odd]),order,(1,1)))


@dataclass(frozen=True)
class Size:
    population: int
    copies: int

    def __post_init__(self):
        if self.population < 1 or self.copies <= 0 or self.copies%6:
            raise ValueError("positive population and a multiple of six copies required")

    @property
    def base(self):
        return FRONT+self.copies*(self.population+2)

    @property
    def order(self):
        return 73*self.base

    def tiles(self, size, extra):
        if not 1 <= size <= self.population or extra not in (0,1):
            raise ValueError("outside the common order")
        return 12*self.base+(self.population+1-size-extra)*(self.copies//6)

    def packet(self, graph, root, extra, light):
        core = rooted_graph(graph,root,self.copies,extra,attachment=partial(fan,8))
        last = len(core)-len(graph)-extra-1
        front = append_tiles(core,last,self.tiles(len(graph),extra),light)
        assert len(front) == self.order
        back = calibration(len(front),attachment=partial(fan,7))
        upper = self.order+BACK
        return two_layers(front,back,services=3*upper,sources=7*upper)


def crossing_estimate(count, back, answer):
    """Only compare signs at midpoints. At every step zero brackets on the left."""
    if count < 1 or back < 1:
        raise ValueError("positive tile count and back mass required")
    lo,hi = 0,count
    while hi-lo > 1:
        mid = (lo+hi)//2
        if answer(mid):
            hi = mid
        else:
            lo = mid
    c = tile_mass(count,hi)
    return hi,(back+c-1)//c


class FixedFile:
    """Print exactly once. For later observation lists the same file and pair are reused."""

    def __init__(self, size):
        self.size = size
        self.back = back_mass(size.order)
        self.case = None

    def receive(self, packet, decorated, rng):
        if self.case is None:
            rich,_ = triangle_rich_cubic(packet.prism)
            self.case = independent_set_print(rich,decorated,seed=17398)
            self.pins = physical_pins(self.case,self.case.frame(0,rng))
            self.taps = packet.taps
        assert self.taps == packet.taps
        observations,pair = packet.physical(self.case)
        return self.case.native.printed,self.pins,observations,pair

    def estimate(self, graph, root, eps, failure, sampler, rng, *, decorated):
        r = self.size.copies
        if r < ceil(F(12000)/eps):
            raise ValueError("insufficient copies")
        def read(extra):
            count = self.size.tiles(len(graph),extra)
            budget = count.bit_length()
            trials = ceil(2*(ceil(2*budget/failure).bit_length()+1)/SLACK**2)
            def answer(light):
                packet = self.size.packet(graph,root,extra,light)
                data = self.receive(packet,decorated,rng)
                hits = 0
                for _ in range(trials):
                    a,b = sampler(*data)
                    hits += a^b
                return F(hits,trials) > MID
            return crossing_estimate(count,self.back,answer)[1]
        return invert(len(graph),r,read(0),read(1),evaluate=partial(attached,8))[1]


def count_at_fixed_length(graph, eps, failure, sampler, rng, *, decorated=False):
    """Conditional polynomial reduction, including the original registered print."""
    eps,failure = F(eps),F(failure)
    if not (0 < eps < 1 and 0 < failure < 1):
        raise ValueError("invalid tolerance")
    n = max(1,len(graph))
    size = Size(n,6*ceil(16000*n/eps))
    return count_general(graph,eps,failure,sampler,rng,decorated=decorated,
                         root_estimator=FixedFile(size).estimate)
