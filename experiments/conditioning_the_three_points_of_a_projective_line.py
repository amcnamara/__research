"""Exact full draws and relative counts at any prescribed triple on a noisy projective line."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from random import SystemRandom

from conditional_implication_moments import solve_gf2
from passive_packet_perfect_sample import coin, weighted_index
from recovering_signed_five_row_paths import recover_printed_junctions
from sampling_signed_projective_line_quartets import COLD, ProjectiveQuartetLaw, complete_minimum_source_word
from winding_at_signed_five_row_junctions import complete_source_word, floor_log2


class ProjectiveLineSlice:
    def __init__(self, law, pins):
        self.law, self.pins = law, dict(pins)
        self.output_coordinates = None
        index = {v:a for a,v in enumerate(law.names) if a}
        if len(self.pins) != 3 or not self.pins.keys() <= index.keys() or any(b not in (0,1) for b in self.pins.values()):
            raise ValueError("fix all three Boolean values of one named line")
        self.ports = tuple((index[v],bit) for v,bit in self.pins.items())
        a,b,c = (i for i,_ in self.ports)
        if a ^ b != c:
            raise ValueError("the three pinned sites must be collinear")
        self.mark = sum(1 << (i-1) for i,_ in self.ports)
        self.parity = sum(self.pins.values())%2
        if law.t == 1:
            self.minimum = None
            return
        g = law.geometry
        self.direct = g.order <= 16
        self.low = defaultdict(list)
        if self.direct:
            self.offset = 0
            for word,energy in law._orbit_representatives():
                if self._allowed(word):
                    self.low[energy].append(word)
        else:
            self.offset = law.base
            for size in range(3):
                for sites in combinations(range(1,g.order),size):
                    error = sum(1 << (v-1) for v in sites)
                    if self._allowed(self.offset ^ error):
                        self.low[law.source_loss(self.offset ^ error)].append(error)
        self.levels = sorted(self.low)
        self.minimum = self.levels[0]
        self.counts = {e:len(words) for e,words in self.low.items()}
        p, q = law.ratio.numerator, law.ratio.denominator
        top = self.levels[-1]
        self.low_den = q**(top-self.minimum)
        self.weights = [self.counts[e]*p**(e-self.minimum)*q**(top-e) for e in self.levels]
        self.low_weight = Q(sum(self.weights),self.low_den)
        if not self.direct:
            self.h = g.order//24
            step = law.ratio**self.h
            self.den = 1 << min(g.points,floor_log2(1/step))
            self.step = self.den*step
            vacant = self.den**g.points
            seeds = (1+self.den)**g.points
            self.envelope = Q(seeds,vacant)
            self.weights = [w*vacant for w in self.weights] + [seeds*self.low_den]

    @classmethod
    def from_printed(cls, printed, pins, t=COLD):
        rows, decorated, coordinates = recover_printed_junctions(printed)
        sector = cls(ProjectiveQuartetLaw(rows,decorated,t),pins)
        sector.output_coordinates = coordinates
        return sector

    def _output(self, word):
        if self.output_coordinates is None:
            return word
        return {abs(actual):word[v] ^ (actual<0) for v,actual in self.output_coordinates.items()}

    def _allowed(self, word):
        return (word & self.mark).bit_count()%2 == self.parity

    def _fix_ports(self, raw):
        shift = solve_gf2((a,bit ^ (raw>>(a-1)&1)) for a,bit in self.ports)
        assert shift is not None
        return raw ^ self.law.geometry.linear[shift]

    def _try_orbit(self, rng):
        choice = weighted_index(self.weights,rng)
        if choice < len(self.levels):
            return self.offset ^ rng.choice(self.low[self.levels[choice]])
        g = self.law.geometry
        error = sum((rng.randrange(self.den+1)==0) << i for i in range(g.points))
        size = error.bit_count()
        raw = self.offset ^ error
        if size < 3 or not self._allowed(raw):
            return None
        # Exactly one nearest error represents each additive orbit.
        if any(((error^line).bit_count(),error^line) < (size,error) for line in g.linear):
            return None
        remaining = self.law.source_loss(raw)-self.minimum-self.h*size
        assert remaining >= 0
        if all(coin(self.step,rng) for _ in range(size)) and all(coin(self.law.ratio,rng) for _ in range(remaining)):
            return raw
        return None

    def sample_junction(self,rng=None):
        rng = SystemRandom() if rng is None else rng
        g = self.law.geometry
        if self.law.t == 1:
            raw = rng.getrandbits(g.points) & ~self.mark
            return raw | sum(bit << (a-1) for a,bit in self.ports)
        while True:
            raw = self._try_orbit(rng)
            if raw is not None:
                return self._fix_ports(raw ^ rng.choice(g.linear))

    def sample_exact(self,rng=None):
        rng = SystemRandom() if rng is None else rng
        law = self.law
        sources = law.source_bits(self.sample_junction(rng))
        full = complete_source_word(law.rows,law.decorated,law.t,sources,rng)
        full.update((v,rng.randrange(2)) for v in law.free_names)
        return self._output(full)

    def minimum_word(self):
        law = self.law
        if law.t == 1:
            cold = ProjectiveQuartetLaw(law.rows,law.decorated,COLD,free_names=law.free_names)
            return self._output(ProjectiveLineSlice(cold,self.pins).minimum_word())
        raw = self._fix_ports(self.offset ^ self.low[self.minimum][0])
        full = complete_minimum_source_word(law.rows,law.decorated,law.source_bits(raw))
        full.update((v,0) for v in law.free_names)
        return self._output(full)

    def relative_partition(self,epsilon):
        epsilon = Q(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative tolerance must belong to (0,1]")
        law = self.law
        g = law.geometry
        power = len(law.rows)+1+len(law.free_names)
        if law.t == 1:
            return (1 << (power+g.points-3))*law.good**len(g.lines)
        normalized = self.low_weight
        if not self.direct:
            tail = self.envelope-1-Q(g.points,self.den)-Q(comb(g.points,2),self.den**2)
            if tail > epsilon*normalized:
                counts = Counter(energy for word,energy in law._orbit_representatives() if self._allowed(word))
                normalized = sum(k*law.ratio**(e-self.minimum) for e,k in counts.items())
        scale = law.good**(len(g.lines)-self.minimum)*law.bad**self.minimum
        return (1 << power)*(g.order//4)*scale*normalized
