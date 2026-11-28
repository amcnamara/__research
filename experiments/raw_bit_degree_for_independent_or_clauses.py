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


class ProjectedTripleProduct:
    """Truncate total raw Fourier degree before squaring; prefix tables retain interference."""

    def __init__(self, n, degree, coefficients):
        if n < 1 or not 0 <= degree <= 3*n or len(coefficients) != 4:
            raise ValueError("invalid triple count, degree, or number of coefficients")
        self.n = n
        self.degree = degree
        self.packet = [[0]*4 for _ in range(8)]
        for word in range(8):
            for mask in range(8):
                j = mask.bit_count()
                self.packet[word][j] += (-1)**((word & mask).bit_count())*coefficients[j]
        norms = [c*a*a for c,a in zip(MULTIPLICITIES,coefficients)]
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
        if word < 0 or word.bit_length() > 3*self.n:
            raise ValueError("word outside the raw triple cube")
        prefix = [1]
        for i in range(self.n):
            prefix = self.extend(prefix,(word >> (3*i)) & 7)
        return Fraction(sum(prefix)**2,8**self.n*self.norm)

    def draw(self, rng):
        prefix = [1]
        word = 0
        for i in range(self.n):
            candidates = [self.extend(prefix,x) for x in range(8)]
            totals = list(accumulate(self.mass(c,self.n-i-1) for c in candidates))
            choice = bisect_right(totals,rng.randrange(totals[-1]))
            prefix = candidates[choice]
            word |= choice << (3*i)
        return word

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
