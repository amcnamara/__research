"""Walsh optimization, exact conditional draws and true mean estimates with a whole plane pinned."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from random import SystemRandom

from conditional_implication_moments import solve_gf2
from dual_channel_decoding_for_an_affine_bank_of_ors import walsh
from marked_temperature_response_of_native_parity_rows import COLD, parity_polynomials
from passive_packet_perfect_sample import coin
from projective_line_native_profiles import recognize_quartets
from recovering_signed_five_row_paths import recover_printed_junctions
from sampling_signed_projective_line_quartets import complete_minimum_source_word
from winding_at_signed_five_row_junctions import complete_source_word, floor_log2


def parity(mask):
    return mask.bit_count()%2


class HyperplanePoints:
    def __init__(self, rows, pins, decorated=False, t=COLD):
        self.rows = tuple(tuple(row) for row in rows)
        self.geometry,self.names,signs = recognize_quartets(self.rows)
        self.decorated, self.t = decorated,Q(t)
        if not 0 < self.t <= 1:
            raise ValueError("expected a positive activity at most one")
        self.output_coordinates = None
        self.gauge = solve_gf2((sum(1 << (a-1) for a in line),signs>>i&1)
                               for i,line in enumerate(self.geometry.lines))
        if self.gauge is None:
            raise ValueError("the projective signing must be consistent")
        self.signs = signs
        names = {v:a for a,v in enumerate(self.names) if a}
        if not pins.keys() <= names.keys() or any(b not in (0,1) for b in pins.values()):
            raise ValueError("pins must name Boolean values on actual point sites")
        values = {names[v]:b^(self.gauge>>(names[v]-1)&1) for v,b in pins.items()}
        size = self.geometry.order
        form = next((w for w in range(1,size) if all(parity(a&w) or a in values for a in range(1,size))),None)
        if form is None:
            raise ValueError("the pinned sites must contain an entire projective hyperplane")
        plane, seen = [0],{0}
        for a in range(1,size):
            if a in seen or parity(a&form):
                continue
            extra = [x^a for x in plane]
            plane.extend(extra)
            seen.update(extra)
        origin = next(a for a in range(1,size) if parity(a&form))
        self.odd = [origin^a for a in plane]
        self.n = len(plane)
        self.all_bits = (1 << self.n)-1
        self.fixed_even = sum(values[a] << (a-1) for a in plane[1:])
        self.fixed_mask = sum(1 << x for x,a in enumerate(self.odd) if a in values)
        self.fixed_bits = sum(values[a] << x for x,a in enumerate(self.odd) if a in values)
        self.free = tuple(i for i in range(self.n) if not (self.fixed_mask>>i&1))
        self.eigenvalues = walsh([0]+[1-2*values[a] for a in plane[1:]])
        top = max(self.eigenvalues)
        leaders = [j for j,v in enumerate(self.eigenvalues) if v==top]
        self.centers = []
        for j in leaders:
            center = sum(parity(j&x) << x for x in range(self.n))
            self.centers.extend((center,self.all_bits^center))
        self.attaining = next((c for c in self.centers if self._compatible(c)),None)
        self.minimum = None if self.attaining is None else self.loss(self.attaining)
        self.gap = 0 if len(leaders)>1 else top - max(v for j,v in enumerate(self.eigenvalues) if j!=leaders[0])
        self.good,bad,self.mean_good,self.contrast = parity_polynomials(decorated).evaluate(self.t)
        self.ratio = bad/self.good
        self.lines = len(self.geometry.lines)
        self.physical_rows = 4*(19+6*int(decorated))*self.lines

    @classmethod
    def from_printed(cls, printed, pins, t=COLD):
        rows,decorated,coordinates = recover_printed_junctions(printed)
        model = cls(rows,pins,decorated,t)
        model.output_coordinates = coordinates
        return model

    def _compatible(self, word):
        return word & self.fixed_mask == self.fixed_bits

    def _raw(self, word):
        odd = sum((word>>x&1) << (a-1) for x,a in enumerate(self.odd))
        return self.gauge ^ self.fixed_even ^ odd

    def loss(self, word):
        return (self.geometry.syndrome(self._raw(word))^self.signs).bit_count()

    def _full(self, word, rng=None):
        raw = self._raw(word)
        points = {v:raw>>(a-1)&1 for a,v in enumerate(self.names) if a}
        if rng is None:
            full = complete_minimum_source_word(self.rows,self.decorated,points)
        else:
            full = complete_source_word(self.rows,self.decorated,self.t,points,rng)
        if self.output_coordinates is None:
            return full
        return {abs(actual):full[v] ^ (actual<0) for v,actual in self.output_coordinates.items()}

    def minimum_word(self):
        if self.attaining is None:
            raise ValueError("no leading character meets the additional odd pins")
        return self._full(self.attaining)

    def _envelope(self):
        if not self.gap or self.attaining is None:
            raise ValueError("expected a unique leading frequency with a compatible orientation")
        h = self.gap//2
        den = 1 << min(self.n,floor_log2(1/self.ratio**h))
        if den < self.n**2:
            raise ValueError("the measured spectral gap is too small for this uniform envelope")
        return h,den

    def _owns(self, center, error):
        size = error.bit_count()
        return 2*size < self.n or (2*size==self.n and center==min(self.centers))

    def _try_word(self, h, den, rng):
        center = rng.choice(self.centers)
        error = sum((rng.randrange(den+1)==0) << i for i in range(self.n))
        word = center^error
        if not self._compatible(word) or not self._owns(center,error):
            return None
        j = error.bit_count()
        excess = self.loss(word)-self.minimum
        assert excess >= h*j
        if coin(self.ratio**excess*den**j,rng):
            return word
        return None

    def sample_exact(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        if self.t==1:
            word = rng.getrandbits(self.n) & ~self.fixed_mask | self.fixed_bits
        else:
            h,den = self._envelope()
            word = self._try_word(h,den,rng)
            while word is None:
                word = self._try_word(h,den,rng)
        return self._full(word,rng)

    def relative_partition(self, epsilon):
        epsilon = Q(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative tolerance must belong to (0,1]")
        if self.t==1:
            return (2 << len(self.free))*self.good**self.lines
        _,den = self._envelope()
        nv = Q(self.n,den)
        tail = 2*nv/(1-nv)
        cutoff = 0
        while tail > epsilon and cutoff < self.n//2:
            cutoff += 1
            tail *= nv
        counts = Counter()
        for j in range(cutoff+1):
            for sites in combinations(range(self.n),j):
                error = sum(1 << x for x in sites)
                for center in self.centers:
                    word = center^error
                    if self._owns(center,error) and self._compatible(word):
                        counts[self.loss(word)-self.minimum] += 1
        normalized = sum(n*self.ratio**e for e,n in counts.items())
        return 2*self.good**self.lines * self.ratio**self.minimum * normalized

    def approximate_junction(self, additive_loss):
        """Return a feasible odd-coset word within the supplied additive ordinary loss."""
        budget = Q(additive_loss)
        if budget <= 0:
            raise ValueError("positive additive loss budget required")
        if self.attaining is not None:
            return self.attaining
        heavy = [a for a,v in enumerate(self.eigenvalues) if abs(v)*self.n > budget]
        delta = budget/(2*self.n**2)
        groups = defaultdict(list)
        fixed = [0]*len(heavy)
        for x in range(self.n):
            pattern = tuple(1-2*parity(a&x) for a in heavy)
            if self.fixed_mask>>x&1:
                sign = 1-2*(self.fixed_bits>>x&1)
                fixed = [v+sign*b for v,b in zip(fixed,pattern)]
            else:
                groups[pattern].append(x)
        grids = []
        for sites in groups.values():
            size = len(sites)
            step = max(1,int(delta*size))
            grids.append(sorted(set(range(0,size+1,step))|{size}))
        best, selected = None,None
        for counts in product(*grids):
            coeff = fixed.copy()
            for (pattern,sites),ones in zip(groups.items(),counts):
                total = len(sites)-2*ones
                coeff = [v+total*b for v,b in zip(coeff,pattern)]
            score = sum(self.eigenvalues[a]*v*v for a,v in zip(heavy,coeff))
            if best is None or score>best:
                best,selected = score,counts
        return self.fixed_bits | sum(1 << x for sites,k in zip(groups.values(),selected) for x in sites[:k])

    def approximate_word(self, additive_loss):
        return self._full(self.approximate_junction(additive_loss))

    def normalized_mean(self, epsilon):
        epsilon = Q(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("additive normalized tolerance must belong to (0,1]")
        if self.t==1:
            # Conditioning raw variables keeps the mean of every quartet independent of its parity.
            return self.lines*self.mean_good/self.physical_rows
        budget = epsilon*self.physical_rows/self.contrast
        if len(self.free)/(1-self.ratio) <= budget:
            raw_mean = self.loss(self.approximate_junction(budget))
        else:
            counts = Counter()
            for cube in range(1 << len(self.free)):
                odd = self.fixed_bits | sum((cube>>j&1) << x for j,x in enumerate(self.free))
                counts[self.loss(odd)] += 1
            least = min(counts)
            weights = {j:n*self.ratio**(j-least) for j,n in counts.items()}
            raw_mean = sum(j*w for j,w in weights.items())/sum(weights.values())
        return (self.lines*self.mean_good+self.contrast*raw_mean)/self.physical_rows
