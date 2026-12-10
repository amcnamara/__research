"""Exact native cutoff certificates for degree-bounded folded mask evaluations."""

from fractions import Fraction as F
from functools import cache
from math import comb, isqrt

from projected_clause_labels_on_the_compact_sat_source import gain_coefficients, power_enclosure


ETA = F(1,2**25)
LEVEL_RATIO = F(1,2**1810)
CUTOFF = F(3,32)
SIGNED_COLLISION = F(85034,85050)
H, GAINS = gain_coefficients()
G = GAINS[0]
assert (H, G) == (F(27065987806868645,2**58), F(44814046060476615,2**58))


@cache
def repeated_collision(u, precision=320):
    """Outward interval for the Dinur–Steurer upper expression on squared collision norm."""
    c = SIGNED_COLLISION
    b = 4*c/(1+c)**2
    lo, hi = power_enclosure(b,u-1,precision)
    def root(n):
        v = c*c*n
        return isqrt((v.numerator << (2*precision)) // v.denominator)
    return F(root(lo),1<<precision), F(root(hi)+1,1<<precision)


def noise_bound(degree, leading_levels):
    """Cap each of the specified leading noise levels and sum the remaining geometric tail."""
    return leading_levels*ETA/2 + degree*ETA**2*LEVEL_RATIO**leading_levels/(1-LEVEL_RATIO)


def required_tail(degree, collision, levels=(0,1)):
    noise = min(noise_bound(degree,j) for j in levels)
    return (H-CUTOFF-55*ETA-noise-G*(degree**2)*collision)/(2*G+F(1,2))


def largest_excluded_degree(collision, tail):
    def excludes(d):
        return required_tail(d,collision) >= tail
    if not excludes(0):
        return -1
    lo, hi = 0, 1
    while excludes(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if excludes(mid):
            lo = mid
        else:
            hi = mid
    return lo


def majority_error(rounds):
    assert rounds % 2 == 1
    return F(sum(comb(rounds,i)*2**i for i in range(rounds//2+1)),3**rounds)


def finite_cutoff():
    lower, upper = repeated_collision(10**10)
    assert lower > 0 and upper-lower < F(1,10**70)
    bound = largest_excluded_degree(upper,F(0))
    assert largest_excluded_degree(lower,F(0)) == bound
    print("10^10 repeats: bound on point collision; largest excluded D by this inequality",
          float(lower),float(upper),bound,flush=True)
    # Exact raw acceptance degree at most 2q. On the folded input, homogenization
    # multiplies an even canonical monomial by the reference bit, so degree <= 2q+1.
    print("excluded canonical classical/exact quantum queries",bound-1,(bound-1)//2,flush=True)
    q, rounds = max(((largest_excluded_degree(upper,4*majority_error(j)**2)-1)//(2*j),j)
                    for j in range(3,112,2))
    eps = majority_error(rounds)
    assert required_tail(2*q*rounds+1,upper) >= 4*eps**2
    print("bounded-error canonical quantum queries, amplification rounds / error",
          q,rounds,float(eps),flush=True)
    d = 73_000_000
    tail = required_tail(d,upper)
    assert tail > F(1,10000)
    # The raw decision-tree truncation pays its overrun probability at uniform masks.
    print("uniform-mask probability of reading over D and expected queries, D =", d,
          float(tail),float((d+1)*tail),flush=True)
    return bound


def large_separation():
    c = SIGNED_COLLISION
    b = 4*c/(1+c)**2
    block = 10**11
    lower, upper = power_enclosure(b,block-1,1600)
    assert 0 < lower < upper < F(1,2**1275)
    u = 28*10**12
    assert u-1 >= 280*(block-1) and F(2,5670)*u <= 10**10
    degree = 1<<89000
    assert 280*1275//2-2*89000==500
    # Here D^2 C < 2^-500, with no enormous printed masks instantiated.
    tail = required_tail(degree,F(1,2**178500),levels=(50,))
    assert noise_bound(degree,50) < F(1,10**6) and tail > F(18,100000)
    print("28 trillion repeats: 2^89000 excluded, optional noise and necessary tail",
          float(noise_bound(degree,50)),float(tail),flush=True)


if __name__=="__main__":
    finite_cutoff()
    large_separation()
