"""Exact terminal response and connected Max-E3-Lin compilation with locally consistent blocks."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache

from gluing_independent_points_of_projective_quartets import print_named_blocks
from marked_temperature_response_of_native_parity_rows import COLD, parity_polynomials
from projective_line_native_profiles import ProjectiveLines
from sampling_signed_projective_line_quartets import complete_minimum_source_word


@cache
def marked_line_census(dimension):
    """Exact additive-orbit census for a fixed finite projective block."""
    geometry = ProjectiveLines(dimension)
    free = [a for a in range(1,geometry.order) if a & (a-1)]
    bins = [Counter(),Counter()]
    syndrome = 0
    marked = geometry.line_index(1,2)
    for j in range(1 << len(free)):
        if j:
            point = free[(j & -j).bit_length()-1]
            syndrome ^= geometry.stars[point]
        bins[syndrome >> marked & 1][syndrome.bit_count()] += 1
    return tuple(tuple(sorted(counts.items())) for counts in bins)


class MarkedLineTransfer:
    def __init__(self, dimension=4, decorated=False, t=COLD):
        if dimension < 2 or not 0 < t <= 1:
            raise ValueError("expected a finite projective block and positive activity at most one")
        good, bad, good_mean, local_contrast = parity_polynomials(decorated).evaluate(t)
        u = bad/good
        self.order = 1 << dimension
        self.lines = (self.order-1)*(self.order-2)//6
        self.physical_rows = 4*(19+6*int(decorated))*self.lines
        masses, means = [], []
        for bins in marked_line_census(dimension):
            terms = [(j, count*u**j) for j,count in bins]
            mass = sum(weight for _,weight in terms)
            masses.append(mass)
            means.append(sum(j*weight for j,weight in terms)/mass)
        scale = Q(self.order,4)*good**self.lines
        self.fixed_anchor = tuple(scale*mass for mass in masses)
        self.ratio = masses[1]/masses[0]
        self.mean = tuple(self.lines*good_mean+local_contrast*e for e in means)

    def normalized_mean(self, wrong_fraction):
        q = Q(wrong_fraction)
        if not 0 <= q <= 1:
            raise ValueError("expected a port violation fraction in [0,1]")
        return (self.mean[0]+(self.mean[1]-self.mean[0])*q)/self.physical_rows


class ConnectedTernaryChecks:
    """Keep exact old loss on its best extension, make all scopes proper, connected and distinct."""
    def __init__(self, equations):
        self.original = tuple((tuple(scope),bit) for scope,bit in equations)
        if not self.original or any(len(scope)!=3 or bit not in (0,1)
                                    or any(type(v) is not int or v<=0 for v in scope)
                                    for scope,bit in self.original):
            raise ValueError("expected a nonempty list of signed three-term binary equations")
        adjacent = defaultdict(set)
        for scope,_ in self.original:
            for v in scope:
                adjacent[v].update(scope)
        self.names = set(adjacent)
        self.cursor = max(self.names)
        self.equations, self.triangles, self.pasches = [], [], []
        for (x,y,z),bit in self.original:
            a,b,c = self._fresh(3)
            self.triangles.append((a,b,c))
            self.equations.extend((((x,a,b),0),((y,b,c),0),((z,c,a),bit)))
        representatives = []
        remaining = set(self.names)
        while remaining:
            root = min(remaining)
            representatives.append(root)
            remaining.remove(root)
            visit = [root]
            while visit:
                new = adjacent[visit.pop()] & remaining
                remaining.difference_update(new)
                visit.extend(new)
        for x,y in zip(representatives,representatives[1:]):
            self._pasch(x,y)
        counts = Counter(v for scope,_ in self.equations for v in scope)
        for v, count in sorted(counts.items()):
            if count == 1:
                self._pasch(v,self._fresh(1)[0])
        self.equations = tuple(self.equations)

    def _fresh(self,n):
        first = self.cursor+1
        self.cursor += n
        return range(first,self.cursor+1)

    def _pasch(self,u,v):
        a,b,c,d = self._fresh(4)
        self.pasches.append((u,v,a,b,c,d))
        self.equations.extend(((scope,0) for scope in ((u,a,b),(u,c,d),(v,a,c),(v,b,d))))

    def extend(self, old):
        if set(old) != self.names or any(b not in (0,1) for b in old.values()):
            raise ValueError("expected a bit for every original name")
        values = dict(old)
        for ((x,y,_),_), (a,b,c) in zip(self.original,self.triangles):
            values[a],values[b],values[c] = 0, values[x], values[x]^values[y]
        for u,v,a,b,c,d in self.pasches:
            values.setdefault(v,0)
            values[a],values[b],values[c],values[d] = 0,values[u],values[v],values[u]^values[v]
        return values


class CollinearProjectivePrint:
    def __init__(self,equations,dimension=4):
        self.equations = tuple((tuple(scope),b) for scope,b in equations)
        if not self.equations or any(len(scope)!=3 or len(set(scope))!=3 or b not in (0,1)
                                     for scope,b in self.equations):
            raise ValueError("each contact row must have three distinct point names and a bit")
        self.geometry = ProjectiveLines(dimension)
        specs = [(dict(zip((1,2,3),scope)),self.geometry.stars[3] if bit else 0)
                 for scope,bit in self.equations]
        self.rows,self.charts = print_named_blocks(dimension,specs)

    def source_at_ports(self,values):
        """Attain d times the number of failed old parity checks at these exact port values."""
        names = {v for scope,_ in self.equations for v in scope}
        if set(values)!=names or any(b not in (0,1) for b in values.values()):
            raise ValueError("expected the exact Boolean contact word")
        word = dict(values)
        for ((x,y,z),b), chart in zip(self.equations,self.charts):
            g = values[x] | (values[y] << 1)
            local = self.geometry.linear[g] ^ (b << 2)
            if (values[x]^values[y]^values[z]) != b:
                local ^= 1 << 2
            word.update((name,local>>(point-1)&1) for point,name in chart.items())
        return word

    def complete_at_ports(self,values,decorated=False):
        return complete_minimum_source_word(self.rows,decorated,self.source_at_ports(values))
