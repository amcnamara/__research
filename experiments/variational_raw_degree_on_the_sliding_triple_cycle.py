"""Finite-block enclosures for the raw-degree threshold on cyclic consecutive ORs."""

from fractions import Fraction as F
from itertools import product
from math import gcd, lcm

from raw_bit_degree_for_independent_or_clauses import ProjectedBlockProduct, walsh_transform


GAMMA = F(3,32)
DUAL_LIMIT = 1/(6*GAMMA)


class OpenHamiltonian:
    """Weighted bit-flip cost plus a diagonal penalty for each all-zero open triple."""

    def __init__(self, kinetic, clauses, coupling):
        self.width = len(kinetic)
        if self.width < 3 or len(clauses) != self.width-2:
            raise ValueError("an open block needs exactly width-2 triple weights")
        flips = [F(w)/2 for w in kinetic]
        penalties = [F(coupling)*w for w in clauses]
        if min(flips) <= 0 or min(penalties) < 0:
            raise ValueError("need positive bit costs and nonnegative clause penalties")
        self.scale = lcm(*(v.denominator for v in flips+penalties))
        self.flips = [int(w*self.scale) for w in flips]
        penalties = [int(w*self.scale) for w in penalties]
        constant = sum(self.flips)
        self.diagonal = [constant+sum(w for i,w in enumerate(penalties) if not x & (7 << i))
                         for x in range(1 << self.width)]
        self.shift = max(self.diagonal)+constant+1

    def apply(self, vector):
        return [diag*vector[x]-sum(w*vector[x ^ (1 << i)] for i,w in enumerate(self.flips))
                for x,diag in enumerate(self.diagonal)]

    def enclose(self, vector, action=None):
        if len(vector) != len(self.diagonal) or min(vector) <= 0:
            raise ValueError("a positive coordinate is required at every word")
        if action is None:
            action = self.apply(vector)
        ratios = [F(total,self.scale*v) for total,v in zip(action,vector)]
        return min(ratios),max(ratios)

    def ground_interval(self, tolerance):
        """Exact positive power iteration until the rational ground bounds meet."""
        if tolerance <= 0:
            raise ValueError("tolerance must be positive")
        vector = [1]*len(self.diagonal)
        while True:
            action = self.apply(vector)
            lo,hi = self.enclose(vector,action)
            if hi-lo <= tolerance:
                return lo,hi
            vector = [self.shift*v-av for v,av in zip(vector,action)]
            common = gcd(*vector)
            if common > 1:
                vector = [v//common for v in vector]


def thermodynamic_interval(width, mesh_steps, energy_tolerance):
    """Rigorous interval from an open ground energy, a dual grid, and two deleted clauses."""
    if width < 3 or mesh_steps < 1 or energy_tolerance <= 0:
        raise ValueError("invalid block size, mesh, or energy tolerance")
    step = DUAL_LIMIT/mesh_steps
    lower = upper = F(0)
    for j in range(mesh_steps+1):
        u = step*j
        model = OpenHamiltonian([1]*width,[1]*(width-2),u)
        lo,hi = model.ground_interval(energy_tolerance*width)
        lower = max(lower,lo/width-u*GAMMA)
        upper = max(upper,hi/width-u*GAMMA)
    return lower,upper+2*DUAL_LIMIT/width+(1+GAMMA)*step/2


def tapered_block(width, coupling):
    """A translated local lower certificate; site costs share the incident clause weights."""
    count = width-2
    clauses = [((i+1)*(count-i))**2 for i in range(count)]
    kinetic = [F(sum(clauses[max(0,i-2):min(count,i+1)]),3) for i in range(width)]
    return OpenHamiltonian(kinetic,clauses,coupling),sum(clauses)


def block_rates(amplitudes):
    """Comparison rates for one repeated open-block amplitude, including both cut clauses."""
    spectrum = walsh_transform(amplitudes)
    width = len(spectrum).bit_length()-1
    if width < 3 or not any(spectrum):
        raise ValueError("a nonzero block on at least three bits is required")
    norm = sum(a*a for a in amplitudes)
    cost = F(sum(s.bit_count()*a*a for s,a in enumerate(spectrum)),width*len(spectrum)*norm)
    losses = sum(a*a*sum(not x & (7 << i) for i in range(width-2))
                 for x,a in enumerate(amplitudes))
    return cost,F(losses+2*norm,width*norm)


def sample_block_cycle(n, degree, amplitudes, rng):
    """Sample and score a projected open-block product, with fair bits in the last remainder."""
    spectrum = walsh_transform(amplitudes)
    width = len(spectrum).bit_length()-1
    if width < 3 or n < width or not 0 <= degree <= n:
        raise ValueError("invalid block, cycle size or degree")
    blocks,remaining = divmod(n,width)
    model = ProjectedBlockProduct(blocks,min(degree,blocks*width),spectrum)
    word = model.draw(rng)
    probability = model.atom(word)/(1 << remaining)
    return word | (rng.getrandbits(remaining) << (blocks*width)),probability


def markov_amplitudes():
    """Rational square roots of the two probabilities for each ordered pair of preceding bits."""
    angles = (F(4483661,10000000),F(2143187,5000000),F(4356959,10000000),F(852791,2000000))
    return tuple(((1-a*a)/(1+a*a),2*a/(1+a*a)) for a in angles)


def markov_expectations(amplitudes):
    if len(amplitudes) != 4 or any(len(row) != 2 or min(row) <= 0 or sum(x*x for x in row) != 1
                                   for row in amplitudes):
        raise ValueError("supply positive square roots of four binary transition laws")
    a,b,c,d = (row[0]**2 for row in amplitudes)
    base = 1/(2+c/(1-a)+(1-b)/d)
    pairs = (base*c/(1-a),base,base,base*(1-b)/d)
    def factor(i,j,k):
        return amplitudes[2*i+j][k]
    overlap = sum(pairs[2*i+j]*factor(i,j,k)*factor(j,k,l)*factor(k,l,m)
                  *factor(i,j,1-k)*factor(j,1-k,l)*factor(1-k,l,m)
                  for i,j,k,l,m in product(range(2),repeat=5))
    return pairs[0]*a,(1-overlap)/2,pairs
