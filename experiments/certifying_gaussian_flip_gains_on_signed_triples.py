"""Rational enclosures for the literal one-site gain on the regular triangle tree."""

from fractions import Fraction as F
from functools import cache
from math import factorial, isqrt

from check_gaussian_witnesses_on_signed_ordinary_triples import asin_small, atan_small


FIXED = 1 << 48
PROBABILITY = 1 << 24


def root_bounds(value):
    scale = 1 << 84
    scaled = value*scale**2
    lower = isqrt(scaled.numerator//scaled.denominator)
    return F(lower, scale), F(lower+1, scale)


@cache
def pi_bounds():
    a, b = atan_small(F(1, 5)), atan_small(F(1, 239))
    return 16*a[0]-4*b[1], 16*a[1]-4*b[0]


def shell_moments(degree, radius=128):
    """Root-neighbor and different-clause neighbor correlations, with outward bounds."""
    q, branch = 2*degree, 2*(degree-1)
    g = [i*(radius+1-i) for i in range(radius+1)]+[0, 0]
    variance = sum(x*x for x in g)
    adjacent = sum(x*y for x, y in zip(g, g[1:]))
    two_step = sum((g[i-1]+g[i+1])**2 for i in range(1, radius+2))
    rho, tau = [], []
    for root in root_bounds(F(branch)):
        m1 = 1-2*root*adjacent/variance
        m2 = 1+(q*g[1]**2+branch*two_step-4*root*adjacent)/variance
        rho.append(m1/q)
        tau.append((m2-q-m1)/(q*(q-2)))
    return tuple(sorted(rho)), tuple(sorted(tau))


def midpoint(bounds):
    assert bounds[1]-bounds[0] < F(1, FIXED)
    return F(round((bounds[0]+bounds[1])*FIXED/2), FIXED)


def normal_pair(degree):
    """p(h)=P(both positive) when a standardized conditional threshold is h."""
    rho, tau = shell_moments(degree)
    assert 0 < tau[0] <= tau[1] < F(1, 50)
    r = ((rho[0]-tau[1])/(1-tau[1]), (rho[1]-tau[0])/(1-tau[0]))
    pi = pi_bounds()
    a = (root_bounds(tau[0]/(1-tau[0]))[0], root_bounds(tau[1]/(1-tau[1]))[1])
    k = (root_bounds((1-r[1])/(1+r[1]))[0], root_bounds((1-r[0])/(1+r[0]))[1])
    phi = (root_bounds(1/(2*pi[1]))[0], root_bounds(1/(2*pi[0]))[1])
    p0 = (F(1, 4)-asin_small(-r[0])[1]/(2*pi[0]),
          F(1, 4)-asin_small(-r[1])[0]/(2*pi[1]))
    assert a[1] < F(1,8) and phi[1] < F(2,5) and 6*a[1]*k[1] < 1
    scale, skew, density = map(midpoint, (a, k, phi))
    terms = [F((-1)**i, 2**i*factorial(i)) for i in range(13)]
    polynomial = [F()] * (4*len(terms))
    polynomial[0] = midpoint(p0)
    for i, v in enumerate(terms):
        polynomial[2*i+1] += density*v/(2*i+1)
        for j, w in enumerate(terms):
            power = 2*(i+j+1)
            polynomial[power] += 2*density**2*v*w*skew**(2*j+1)/((2*j+1)*power)
    return scale, [round(x*FIXED) for x in polynomial], round(density*FIXED)


def horner(coefficients, x):
    value = 0
    for coefficient in reversed(coefficients):
        value = coefficient+(value*x//FIXED)
    return value


EXPONENTIAL = [round(F((-1)**j, factorial(j))*FIXED) for j in range(15)]


def density_at(z, density):
    # z^2/64 <= 9/16 for |z| <= 6. Five squarings restore exp(-z^2/2).
    small = round(z*z*FIXED/64)
    value = horner(EXPONENTIAL, small)
    for _ in range(5):
        value = value*value//FIXED
    return value*density//FIXED


def binomial_masses(n, chance):
    """Integer mass numerators with common denominator PROBABILITY**n."""
    complement = PROBABILITY-chance
    assert 0 < chance < PROBABILITY
    mass = complement**n
    result = [mass]
    for i in range(1, n+1):
        mass = mass*(n-i+1)*chance//(i*complement)
        result.append(mass)
    return result


def absolute_difference(k, n, left, right):
    """E|X-Y| in integer units for independent X~Bin(k,left), Y~Bin(n,right)."""
    u, v = binomial_masses(k, left), binomial_masses(n, right)
    su, sv = PROBABILITY**k, PROBABILITY**n
    pu = pv = total = 0
    for i in range(max(k, n)):
        if i < len(u):
            pu += u[i]
        if i < len(v):
            pv += v[i]
        total += (su-pu)*pv + (sv-pv)*pu
    return total


@cache
def gain_interval(degree, plus, divisions=256):
    scale, polynomial, density = normal_pair(degree)
    total = 0
    for i in range(6*divisions):
        z = F(2*i+1, 2*divisions)
        h = round(scale*z*FIXED)
        up, down = (horner(polynomial, value)*PROBABILITY//FIXED for value in (h, -h))
        values = absolute_difference(plus, degree-plus, up, down)
        if 2*plus == degree:
            values *= 2
        else:
            values += absolute_difference(plus, degree-plus, down, up)
        total += density_at(z, density)*values
    absolute = F(total, divisions*FIXED*PROBABILITY**degree)
    # Conditional threshold movement, probability rounding, normal midpoint
    # quadrature, density rounding and the two discarded tails respectively.
    error = degree*(F(1, 20*divisions) + F(2, PROBABILITY) + F(1, 2*divisions**2)
                    + F(12, 1 << 30) + F(1, 1 << 24))
    rho, _ = shell_moments(degree)
    pi = pi_bounds()
    sign_mean = (-degree*asin_small(-rho[0])[1]/pi[0],
                 -degree*asin_small(-rho[1])[0]/pi[1])
    return (absolute-error+sign_mean[0])/2, (absolute+error+sign_mean[1])/2


def greedy_floor(degree, floor, depth=640):
    """Prove the finite-neighborhood lower bound using rational integer powers."""
    q = 2*degree
    tail = F(q**depth, factorial(depth+1))
    desired = floor+tail
    return desired < F(1,3) and (1-3*desired)**(q-3)*(q-2)**3 > 1


def fixed_power(value, exponent):
    """Round every product downward. The total absolute loss is < exponent/FIXED."""
    accumulated = FIXED
    while exponent:
        if exponent & 1:
            accumulated = accumulated*value//FIXED
        value = value*value//FIXED
        exponent //= 2
    return accumulated


@cache
def boundary_occupancy(degree, depth=20, mesh=4096):
    """Outward bounds at either extreme boundary of a regular tree of triangles."""
    branch = 2*(degree-1)
    lows = highs = [FIXED]*(mesh+1)
    answers = []
    for level in range(depth+1):
        if level >= depth-1:
            q = 2*degree
            low = [fixed_power(v,q) for v in lows]
            high = [min(FIXED, fixed_power(v,q)+q) for v in highs]
            lo = F(2*sum(low)-low[0]-low[-1],2*mesh*FIXED)-F(q,8*mesh**2)
            hi = F(2*sum(high)-high[0]-high[-1],2*mesh*FIXED)
            answers.append((lo,hi))
        if level == depth:
            break
        low = [fixed_power(v,branch) for v in lows]
        high = [min(FIXED,fixed_power(v,branch)+branch) for v in highs]
        lows, highs = [FIXED], [FIXED]
        sum_lo = sum_hi = 0
        gap = (branch*FIXED+8*mesh**2-1)//(8*mesh**2)
        for i in range(1,mesh+1):
            sum_lo += low[i-1]+low[i]
            sum_hi += high[i-1]+high[i]
            lows.append(max(0,FIXED-(sum_hi+2*mesh-1)//(2*mesh)))
            highs.append(min(FIXED,FIXED-sum_lo//(2*mesh)+gap))
    return min(a for a,_ in answers), max(b for _,b in answers)
