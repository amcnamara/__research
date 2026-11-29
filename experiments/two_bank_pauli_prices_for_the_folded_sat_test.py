"""Exact bivariate bank scores after the shared sign of a Pauli pivot is averaged out."""

from fractions import Fraction as F
from math import comb

from exact_exterior_sign_balance_on_the_complete_pivot_reduction import COST_TILT, COUNT_TILT
from pauli_pair_scores_on_balanced_stars import bernstein


def bank_polynomial(n,i,u):
    # The doubly false count i carries (1+x)^i; all remaining pairs use U+Vx.
    cap, slope = 1+2*u,1-2*u
    prefactor = F(comb(n,i),4**n)*u**(2*i)
    out = [F(0)]*(n+1)
    for j in range(i+1):
        for k in range(n-i+1):
            out[j+k] += prefactor*comb(i,j)*comb(n-i,k)*cap**(n-i-k)*slope**k
    return out


def bank_score_coefficients(n,tilted):
    u = COUNT_TILT if tilted else F(1)
    bank = [bank_polynomial(n,i,u) for i in range(n+1)]
    cost = [COST_TILT**k / u**(2*n) if tilted else F(k,2*n) for k in range(n+1)]
    rows = [[sum(cost[min(i,j)]*bank[j][b] for j in range(n+1)) for b in range(n+1)]
            for i in range(n+1)]
    return [[sum(bank[i][a]*rows[i][b] for i in range(n+1)) for b in range(n+1)]
            for a in range(n+1)]


def translate(coeffs,left,right):
    # Substitute v = left + (right-left) z in a polynomial given in powers of v.
    return [sum(coeffs[j]*comb(j,k)*left**(j-k)*(right-left)**k for j in range(k,len(coeffs)))
            for k in range(len(coeffs))]


def certified_secant(n,tilted,intervals=4):
    """Enclose the score change divided by (x²+y²)/2 over the full signed square."""
    if n<2 or intervals<1:
        raise ValueError("need at least two rows per bank and a nonempty interval partition")
    coefficients = bank_score_coefficients(n,tilted)
    sign = 1 if tilted else -1
    # Use t = x² and v = y/x after transposing the two banks to make |y|<=|x|.
    surface = [[F(0)]*(n+1) for _ in range(n)]
    for a,b in ((a,b) for a in range(n+1) for b in range(n+1) if (a+b)%2==0 and a+b):
        surface[(a+b)//2-1][b] += sign*coefficients[a][b]
    in_t = list(zip(*(bernstein(c) for c in zip(*surface))))
    denominator = [F(1,2),0,F(1,2)]+[0]*(n-2)
    bounds = []
    for j in range(intervals):
        left,right = -1+F(2*j,intervals),-1+F(2*(j+1),intervals)
        weights = bernstein(translate(denominator,left,right))
        assert min(weights)>0
        for row in in_t:
            coef = bernstein(translate(row,left,right))
            bounds.extend(x/w for x,w in zip(coef,weights))
    return coefficients[0][0],min(bounds),max(bounds),bounds
