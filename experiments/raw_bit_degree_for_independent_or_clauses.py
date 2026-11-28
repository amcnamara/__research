"""Native cutoff, exact masses and draws for degree-projected products on raw OR triples."""

from bisect import bisect_right
from fractions import Fraction
from itertools import accumulate
from math import comb, gcd, lcm


GAMMA = Fraction(3, 32)
MULTIPLICITIES = (1, 3, 3, 1)


def packet_parameters(z):
    """Rank-one coupling, failed mass and mean Fourier cost at rational ground energy z."""
    z = Fraction(z)
    if not 0 < z < 1:
        raise ValueError("the ground energy must lie between zero and one")
    coefficients = tuple(1/(z-j) for j in range(4))
    first = sum(c*a for c,a in zip(MULTIPLICITIES,coefficients))/8
    second = sum(c*a*a for c,a in zip(MULTIPLICITIES,coefficients))/8
    if first <= 0:
        raise ValueError("the ground energy must have a positive coupling")
    coupling = 1/first
    failed = first**2/second
    return coupling, failed, z-coupling*failed


def critical_bracket(bits=50):
    """Rational enclosures of the critical energy and raw degree per clause."""
    if bits < 1:
        raise ValueError("use a positive precision")
    lo, hi = Fraction(1,50), Fraction(1,30)
    while True:
        lower = lo-GAMMA*packet_parameters(hi)[0]
        upper = hi-GAMMA*packet_parameters(lo)[0]
        if upper-lower <= Fraction(1,1 << bits):
            return (lo,hi),(lower,upper)
        mid = (lo+hi)/2
        if packet_parameters(mid)[1] > GAMMA:
            lo = mid
        else:
            hi = mid


def ground_coefficients(z):
    """Common integer multiple of the four amplitudes in the raw Fourier basis."""
    packet_parameters(z)
    values = [1/(Fraction(z)-j) for j in range(4)]
    scale = lcm(*(x.denominator for x in values))
    integers = [int(x*scale) for x in values]
    divisor = gcd(*integers)
    return tuple(x//divisor for x in integers)


def multiply(left, right, degree):
    result = [0]*min(degree+1,len(left)+len(right)-1)
    for j,b in enumerate(right):
        for i in range(min(len(left),len(result)-j)):
            result[i+j] += left[i]*b
    return result


def walsh_transform(values):
    """Unnormalized Boolean Fourier transform, also used to evaluate a shell of characters."""
    result = list(values)
    width = len(result)
    if not width or width & (width-1):
        raise ValueError("the Boolean transform length must be a power of two")
    step = 1
    while step < width:
        for base in range(0,width,2*step):
            for i in range(base,base+step):
                left,right = result[i],result[i+step]
                result[i],result[i+step] = left+right,left-right
        step *= 2
    return result


class ProjectedBlockProduct:
    """Truncate total raw Fourier degree of repeated Boolean blocks before squaring."""

    def __init__(self, n, degree, coefficients):
        self.alphabet = len(coefficients)
        self.width = self.alphabet.bit_length()-1
        if self.width < 1 or 1 << self.width != self.alphabet or n < 1 or not 0 <= degree <= self.width*n:
            raise ValueError("invalid block count, Fourier table length or degree")
        self.n = n
        self.degree = degree
        shells = []
        norms = []
        for j in range(self.width+1):
            shell = [a if i.bit_count() == j else 0 for i,a in enumerate(coefficients)]
            shells.append(walsh_transform(shell))
            norms.append(sum(a*a for a in shell))
        self.packet = list(zip(*shells))
        self.suffix = [[1]]
        for _ in range(n):
            self.suffix.append(multiply(self.suffix[-1],norms,degree))
        self.norm = sum(self.suffix[n])
        if not self.norm:
            raise ValueError("the degree truncation annihilates the entire product")

    def extend(self, prefix, word):
        return multiply(prefix,self.packet[word],self.degree)

    def mass(self, prefix, remaining):
        """Squared norm after fixing the prefix and averaging only the remaining raw bits."""
        partial = list(accumulate(prefix))
        return sum(weight*partial[min(len(partial)-1,self.degree-k)]**2
                   for k,weight in enumerate(self.suffix[remaining]))

    def atom(self, word):
        if word < 0 or word.bit_length() > self.width*self.n:
            raise ValueError("word outside the raw block cube")
        prefix = [1]
        for i in range(self.n):
            prefix = self.extend(prefix,(word >> (self.width*i)) & (self.alphabet-1))
        return Fraction(sum(prefix)**2,self.alphabet**self.n*self.norm)

    def draw(self, rng):
        prefix = [1]
        word = 0
        for i in range(self.n):
            candidates = [self.extend(prefix,x) for x in range(self.alphabet)]
            totals = list(accumulate(self.mass(c,self.n-i-1) for c in candidates))
            choice = bisect_right(totals,rng.randrange(totals[-1]))
            prefix = candidates[choice]
            word |= choice << (self.width*i)
        return word


class ProjectedTripleProduct(ProjectedBlockProduct):
    """A triple-symmetric amplitude with exact probability of passing its disjoint ORs."""

    def __init__(self, n, degree, coefficients):
        if len(coefficients) != 4:
            raise ValueError("supply four degree-shell coefficients for a triple")
        super().__init__(n,degree,[coefficients[i.bit_count()] for i in range(8)])

    def passing_probability(self):
        """Binomial inversion on exact all-failed prefix masses at the strict cutoff."""
        last = (3*self.n-1)//32
        denominator = 8**self.n*self.norm
        numerator = denominator
        prefix = [1]
        for k in range(1,self.n+1):
            prefix = self.extend(prefix,0)
            if k > last:
                coefficient = (-1)**(k-last)*comb(k-1,last)*comb(self.n,k)
                numerator += coefficient*8**(self.n-k)*self.mass(prefix,self.n-k)
        return Fraction(numerator,denominator)


def subcritical_bound(n, degree, occurrence, powers, z):
    """Passing upper bound for any n signed proper triples of maximum occurrence at most Δ."""
    if n < 1 or degree < 0 or occurrence < 1 or powers < 0:
        raise ValueError("invalid size, degree, occurrence limit or power count")
    coupling = packet_parameters(z)[0]
    mean_floor = (n*Fraction(z)-occurrence*(degree+3*powers))/coupling
    ratio = (n-mean_floor)/(n*(1-GAMMA))
    return min(Fraction(1),ratio**(2*powers))
