"""Minimum-codimension affine subflats admitting a single fixed block repair."""

from dataclasses import dataclass
from fractions import Fraction

from correctable_bell_outcomes_on_cubic_sat_links import CubicBellLinks
from dense_affine_conditioning import Chart, outcome
from pairing_guards_by_private_right_flips import linear_basis


def bit_sites(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


@dataclass(frozen=True)
class FixedRepair:
    chart: Chart
    locked: int
    values: int

    def apply(self,x):
        return (x & ~self.locked) | self.values


class AffineRepairSearch:
    def __init__(self,block_widths,forbidden):
        self.blocks = []
        n = 0
        for width in block_widths:
            if not isinstance(width,int) or width < 1:
                raise ValueError("editable blocks must contain a positive integer number of bits")
            self.blocks.append((n,width,((1<<width)-1)<<n))
            n += width
        self.sites = n
        self.events = []
        self.width = 1
        self.fanout = 1
        for mask,value in dict.fromkeys(forbidden):
            if not 0 <= mask < 1<<n or value < 0 or value & ~mask:
                raise ValueError("forbidden corner outside the physical coordinates")
            bits = tuple((bit,int(bool(bit & value))) for bit in bit_sites(mask))
            touched = tuple(block for block in self.blocks if mask & block[2])
            fanout = sum((1<<width)-(1<<(width-(group & mask).bit_count())) for _,width,group in touched)
            self.width = max(self.width,len(bits))
            self.fanout = max(self.fanout,fanout)
            self.events.append((mask,value,bits,touched))

    def normalize(self,chart):
        if any(not 0 <= x < 1<<self.sites for x in (chart.offset,*chart.directions)):
            raise ValueError("the supplied affine chart exceeds the coordinate range")
        return Chart(chart.offset,tuple(linear_basis(chart.directions).values()))

    def first_reachable(self,repair):
        for mask,value,bits,touched in self.events:
            if (value^repair.values) & mask & repair.locked:
                continue
            free = [(bit,val) for bit,val in bits if not bit & repair.locked]
            bad,halves = outcome(repair.chart,free)
            if bad is not None:
                return (mask,value,touched),bad,halves
        return None,None,()

    def fixed(self,chart,edits,codimension):
        """Search with exact budgets. An overwrite reopens constraints skipped at its parent."""
        if any(not isinstance(v,int) or v < 0 for v in (edits,codimension)):
            raise ValueError("expected nonnegative integer budgets")
        chart = self.normalize(chart)
        stack = [(FixedRepair(chart,0,0),edits,codimension)]
        visited = 0
        while stack:
            repair,left,depth = stack.pop()
            visited += 1
            event,bad,halves = self.first_reachable(repair)
            if event is None:
                return repair,visited
            mask,value,touched = event
            if left:
                for start,width,group in touched:
                    if group & repair.locked:
                        continue
                    for symbol in range(1<<width):
                        bits = symbol<<start
                        if (bits^value) & mask & group:
                            changed = FixedRepair(repair.chart,repair.locked | group,repair.values | bits)
                            stack.append((changed,left-1,depth))
            if depth:
                for half in halves:
                    stack.append((FixedRepair(half,repair.locked,repair.values),left,depth-1))
        return None,visited

    def codimension_cap(self,dimension,edits,rho):
        """Density-increase bound with beta=1/2, capped at the input flat dimension."""
        rho = Fraction(rho)
        if not 0 < rho <= 1 or not isinstance(edits,int) or edits < 0:
            raise ValueError("supply a positive probability floor and a nonnegative edit budget")
        if self.width*edits >= dimension:
            return dimension
        scale = 1<<self.width
        gain = Fraction(2*scale-1,2*(scale-1))
        density = rho/(2*self.fanout)**edits
        bound = self.width*edits
        while bound < dimension and density*gain <= 1:
            density *= gain
            bound += 1
        return bound

    def minimum(self,chart,edits,rho):
        chart = self.normalize(chart)
        limit = self.codimension_cap(len(chart.directions),edits,rho)
        nodes = 0
        for d in range(limit+1):
            found,visited = self.fixed(chart,edits,d)
            nodes += visited
            if found is not None:
                return found,nodes,d
        return None,nodes,limit


def cubic_occurrence_search(rows):
    source = CubicBellLinks(rows)
    forbidden = [(7<<(3*j),s<<(3*j)) for j in range(source.m)
                 for s in (0,3,5,6,7)]
    for star in source.stars:
        first,*others = bit_sites(star)
        for other in others:
            forbidden.extend(((first|other,first),(first|other,other)))
    return source,AffineRepairSearch([3]*source.m,forbidden)
