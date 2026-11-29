"""Recognize collinear joins and decode their shared projective parity system from the input."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache, cached_property
from itertools import combinations
from random import SystemRandom

from collinear_ports_in_projective_quartet_assemblies import MarkedLineTransfer
from conditioning_the_three_points_of_a_projective_line import ProjectiveLineSlice
from gluing_independent_points_of_projective_quartets import split_private_blocks
from passive_packet_perfect_sample import coin
from projective_line_native_profiles import ProjectiveLines, recognize_quartets
from recovering_signed_five_row_paths import recover_printed_junctions
from sampling_signed_projective_line_quartets import COLD, ProjectiveQuartetLaw, consistent_section, majority_line_section, complete_minimum_source_word
from winding_at_signed_five_row_junctions import complete_source_word, floor_log2


class OuterLineLaw:
    """The actual port marginal at a supplied rational marked-block odds ratio."""
    def __init__(self, geometry, signs, ratio):
        self.g,self.signs,self.ratio = geometry,signs,Q(ratio)
        if not 0 < self.ratio <= 1:
            raise ValueError("expected marked odds in (0,1]")
        self.center,self.errors = majority_line_section(geometry,signs)
        self.degree = max((star&self.errors).bit_count() for star in geometry.stars)
        self.certified = self.center is not None and 12*self.degree <= geometry.order-4
        self.small = geometry.order <= 16
        if self.small:
            self.minimum = min(self.menu)
        elif self.certified:
            self.minimum = self.errors.bit_count()
        elif self.ratio==1:
            self.minimum = None
        else:
            raise ValueError("the received outer signs fail the local incident-error certificate")
        if self.certified and not self.small and self.ratio<1:
            slope6 = geometry.order-12*self.degree
            limit = geometry.points
            bits = floor_log2(1/self.ratio)*slope6//6
            if bits < limit:
                bits = floor_log2(1/self.ratio**slope6)//6
            self.den = 1 << min(limit,bits)

    def loss(self, word):
        return (self.g.syndrome(word)^self.signs).bit_count()

    @cached_property
    def menu(self):
        # One representative per additive orbit by zeroing all basis values.
        free = [a for a in range(1,self.g.order) if a&(a-1)]
        levels = {}
        word = syn = 0
        for j in range(1 << len(free)):
            if j:
                a = free[(j&-j).bit_length()-1]
                word ^= 1 << (a-1)
                syn ^= self.g.stars[a]
            levels.setdefault((syn^self.signs).bit_count(),[]).append(word)
        return levels

    def minimizing_word(self):
        if self.certified:
            return self.center
        if self.small:
            return self.menu[self.minimum][0]
        raise ValueError("no certified minimizing port assignment on this input")

    @cached_property
    def small_higher(self):
        return [(w,j-self.minimum) for j,words in self.menu.items() if j>self.minimum for w in words]

    def sample(self, rng):
        g = self.g
        if self.ratio==1:
            return rng.getrandbits(g.points)
        if self.small:
            low = self.menu[self.minimum]
            mass = len(self.small_higher)*self.ratio
            while True:
                if not coin(mass/(len(low)+mass),rng):
                    return rng.choice(low)^rng.choice(g.linear)
                word,excess = rng.choice(self.small_higher)
                if all(coin(self.ratio,rng) for _ in range(excess-1)):
                    return word^rng.choice(g.linear)
        while True:
            error = sum((rng.randrange(self.den+1)==0) << i for i in range(g.points))
            j = error.bit_count()
            if j and any(((error^c).bit_count(),error^c) < (j,error) for c in g.linear):
                continue
            word = self.center^error
            excess = self.loss(word)-self.minimum
            if not j or coin(self.ratio**excess*self.den**j,rng):
                return word^rng.choice(g.linear)

    def relative_orbit_sum(self, epsilon):
        """Relative to one minimum word, summed over distinct additive orbits."""
        epsilon = Q(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative tolerance must belong to (0,1]")
        if self.ratio==1:
            return Q(1 << self.g.points,self.g.order)
        if self.small:
            low = len(self.menu[self.minimum])
            if len(self.small_higher)*self.ratio <= epsilon*low:
                return Q(low)
            counts = {j-self.minimum:len(words) for j,words in self.menu.items()}
        else:
            p = self.g.points
            nv = Q(p,self.den)
            if nv* p > 1:
                counts = {j-self.minimum:len(words) for j,words in self.menu.items()}
            else:
                cutoff = 0
                tail = nv/(1-nv)
                while tail > epsilon and cutoff < p:
                    cutoff += 1
                    tail *= nv
                counts = Counter()
                for j in range(cutoff+1):
                    for sites in combinations(range(p),j):
                        error = sum(1 << i for i in sites)
                        if all((j,error)<=((error^c).bit_count(),error^c) for c in self.g.linear):
                            counts[self.loss(self.center^error)-self.minimum] += 1
        return sum(n*self.ratio**e for e,n in counts.items())


@cache
def inner_tables(decorated,t):
    geometry = ProjectiveLines(4)
    law = ProjectiveQuartetLaw(geometry.raw_rows(),decorated,t)
    slices = [ProjectiveLineSlice(law,{a:(pattern>>(a-1))&1 for a in (1,2,3)}) for pattern in range(8)]
    transfer = MarkedLineTransfer(4,decorated,t)
    return geometry,slices,transfer


def local_chart(rows, shared):
    g,names,signs = recognize_quartets(rows)
    if g.order!=16:
        raise ValueError("expected a fifteen-point inner block")
    section = consistent_section(g,signs)
    ports = [a for a,v in enumerate(names) if v in shared]
    if section is None or len(ports)!=3 or ports[0]^ports[1]!=ports[2]:
        raise ValueError("expected a consistent inner block with three collinear shared points")
    order = [0,*ports]
    for a in range(1,16):
        if a not in order:
            order += [x^a for x in order]
    gauge = sum((section>>(a-1)&1) << i for i,a in enumerate(order[1:]))
    return tuple(names[a] for a in order[1:]),gauge


class ProjectivePortSource:
    """Recover both geometries and lift any given port word on unrestricted outer signs."""
    def __init__(self, rows, decorated=False):
        self.rows = tuple(tuple(r) for r in rows)
        self.decorated = decorated
        self.output_coordinates = None
        _,assigned,shared = split_private_blocks(self.rows)
        self.charts = [local_chart(block,shared) for block in assigned]
        virtual = []
        for names,gauge in self.charts:
            preference = (gauge&7).bit_count()%2
            for corner in range(8):
                if corner.bit_count()%2 != preference:
                    virtual.append(tuple(-v if corner>>i&1 else v for i,v in enumerate(names[:3])))
        self.geometry,self.names,self.signs = recognize_quartets(virtual)
        if set(self.names[1:])!=shared:
            raise ValueError("the outer geometry must cover all shared point sites")
        self.inner = ProjectiveLines(4)

    @classmethod
    def from_printed(cls, printed,*args):
        rows,decorated,coordinates = recover_printed_junctions(printed)
        model = cls(rows,decorated,*args)
        model.output_coordinates = coordinates
        return model

    def _sources(self, outer_word, rng=None, slices=None):
        if type(outer_word) is not int or not 0<=outer_word<1<<self.geometry.points:
            raise ValueError("expected the complete recovered outer point word")
        values = {v:outer_word>>(a-1)&1 for a,v in enumerate(self.names) if a}
        for names,gauge in self.charts:
            pattern = (gauge&7)^sum(values[v] << i for i,v in enumerate(names[:3]))
            if rng is None:
                local = self.inner.linear[pattern&3]
                local ^= (local^pattern)&4
            else:
                local = slices[pattern].sample_junction(rng)
            word = local^gauge
            values.update((v,word>>i&1) for i,v in enumerate(names))
        return values

    def _output(self, word):
        if self.output_coordinates is None:
            return word
        return {abs(v):word[a] ^ (v<0) for a,v in self.output_coordinates.items()}

    def complete_at_ports(self,word):
        return self._output(complete_minimum_source_word(self.rows,self.decorated,self._sources(word)))


class JoinedProjectiveLines(ProjectivePortSource):
    def __init__(self, rows,decorated=False,t=COLD):
        super().__init__(rows,decorated)
        self.t = Q(t)
        self.inner,self.slices,self.transfer = inner_tables(decorated,self.t)
        self.outer = OuterLineLaw(self.geometry,self.signs,self.transfer.ratio)

    @classmethod
    def from_printed(cls,printed,t=COLD):
        return super().from_printed(printed,t)

    def minimizing_sources(self):
        return self._sources(self.outer.minimizing_word())

    def minimum_word(self):
        return self.complete_at_ports(self.outer.minimizing_word())

    def sample_exact(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        points = self._sources(self.outer.sample(rng),rng,self.slices)
        return self._output(complete_source_word(self.rows,self.decorated,self.t,points,rng))

    def partition_factors(self, epsilon):
        """An absolute relative estimate as rational (base, exponent) factors."""
        normalized = self.outer.relative_orbit_sum(epsilon)
        return ((2*self.outer.g.order*normalized,1),(self.transfer.fixed_anchor[0],len(self.charts)),
                (self.outer.ratio,self.outer.minimum or 0))

    def relative_partition(self, epsilon):
        (a,i),(b,j),(c,k) = self.partition_factors(epsilon)
        return a**i*b**j*c**k
