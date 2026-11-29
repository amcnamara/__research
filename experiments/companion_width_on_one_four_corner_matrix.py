"""A common 3-XOR matrix with address-ordered companion prints and legal half-row routings."""

from array import array
from dataclasses import dataclass
from itertools import product
from math import isqrt

from counting_logic_through_reference_hubs import four_corners
from counting_rounds_on_doubled_four_corner_prints import short_mixed_edges, with_low_ports
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from sampler_local_views import mgg_edges
from stable_signed_colors_on_robust_reprints import reference_translate, translated_links


@dataclass(frozen=True)
class CompanionLayout:
    run: int
    batch: int

    def __post_init__(self):
        if self.run<1 or self.batch<1 or self.batch%(self.run*self.run):
            raise ValueError("batch size must be a positive multiple of the squared third-shore run")

    @property
    def degree(self):
        return 6*self.run**2

    @property
    def rows(self):
        return 18*self.batch**2

    @property
    def width(self):
        return self.rows//self.degree

    @property
    def reference_side(self):
        return 72*self.batch

    def third(self,row):
        batch,slot = divmod(row,self.batch)
        return (batch//(6*self.run))*(self.batch//self.run)+slot//self.run

    def names(self,edge,row,address):
        variables = (edge[0],self.width+edge[1],2*self.width+self.third(row))
        return tuple(1+2*x+a for x,a in zip(variables,address))

    def packets(self):
        for u,v in product((0,1),repeat=2):
            for first in range(0,self.rows,self.batch):
                for sheet in (0,1):
                    for row in range(first,first+self.batch):
                        yield row,u,v,sheet

    def clauses(self,edges,rhs):
        if len(edges)!=self.rows or len(rhs)!=self.rows:
            raise ValueError("the ordered matrix and right-hand side must fit the physical layout")
        return [c for row,u,v,sheet in self.packets()
                for c in four_corners(self.names(edges[row],row,(sheet,sheet^u^rhs[row],v)),u^v)]

    def lift(self,edges,rhs):
        third_routings = {i:translated_links for i in range(4*self.width+1,6*self.width+1)}
        return RobustMatchingLift(self.clauses(edges,rhs),13,reference_links=translated_links,
                                  wire_routings=third_routings)

    def background(self):
        q = self.reference_side
        ref_start = self.rows
        third_start = ref_start+q*q//2
        graph = [set() for _ in range(third_start+self.width)]
        def orbit(index):
            x,y = divmod(index,q)
            return ref_start+x*(q//2)+y%(q//2)
        def add(u,v):
            if u!=v:
                graph[u].add(v)
                graph[v].add(u)
        for x,y in mgg_edges(q):
            add(orbit(x),orbit(y))
        for index,(row,_,_,sheet) in enumerate(self.packets()):
            if sheet==0:
                for offset in range(36):
                    add(row,orbit(36*index+offset))
                add(row,third_start+self.third(row))
        return graph


def locally_flat_rhs(background,edges,width,cycle_limit,rng):
    """Freeze the B-incidences of short mixed cycles before choosing the other charges."""
    graph = with_low_ports(background,edges,width)
    start = len(background)
    frozen = {row for wire,row in short_mixed_edges(graph,start,cycle_limit) if wire>=start+width}
    return [0 if row in frozen else rng.randrange(2) for row in range(len(edges))],frozen,graph


def sheet_map(layout, start, finish, delta, b_flips):
    """Map an entire print when the B-shore charges come from a vector of site flips."""
    gates = []
    for index, (_, _, _, sheet) in enumerate(layout.packets()):
        other = index + (1 - 2*sheet) * layout.batch * delta
        gates.extend(range(14*other, 14*other+14))
    modules = array("i", [-1]) * len(start.modules)
    for g, other in enumerate(gates):
        for j in range(6):
            modules[6*g+j] = 6*other+j
    wires = {0: 0}
    for i in range(3*layout.width):
        shore, position = divmod(i, layout.width)
        flip = (delta, delta ^ b_flips[position], 0)[shore]
        for bit in (0, 1):
            wires[1+2*i+bit] = 1+2*i+(bit ^ flip)
    for g, k in enumerate(gates):
        if start.gates[g][2]:
            wires[start.gates[g][2]] = finish.gates[k][2]
    for wire, hubs in start.hubs.items():
        dest = finish.hubs[wires[wire]]
        side = isqrt(len(hubs))
        if len(hubs) != len(dest) or len(hubs) != side*side:
            raise ValueError("the mapped wires must have matching square grids")
        translate = delta and (wire == 0 or 4*layout.width < wire <= 6*layout.width)
        for j, module in enumerate(hubs):
            modules[module] = dest[reference_translate(j, side) if translate else j]
    fibers = array("i", [-1]) * start.fibers
    for module, dest in enumerate(modules):
        for left, right in zip(start.modules[module], finish.modules[dest]):
            for f, k in zip(left, right):
                if fibers[f] not in (-1, k):
                    raise ValueError("the proposed sheet map disagrees across a seam")
                fibers[f] = k
    return gates, modules, fibers
