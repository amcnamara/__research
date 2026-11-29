"""Check calibrated branch probabilities, the Bernoulli radius, and opaque odds controls."""

from fractions import Fraction as F
from math import cosh, exp, expm1, log, log1p, sqrt
from random import Random

from centering_the_odds_of_one_pinned_signed_sat_row import CALIBRATION_ERROR, centered_coin


def shifted(p, t):
    return t*p/(1-p+t*p)


def divergence(q, p):
    if q == p:
        return 0.
    return ((float(q)*log(float(q/p)) if q else 0.) +
            (float(1-q)*log(float((1-q)/(1-p))) if q < 1 else 0.))


def calibration():
    error = CALIBRATION_ERROR
    odds_factor = (1+2*error)/(1-2*error)
    step = F(2049,2048)
    bound = (log(float(odds_factor*step))+2**-25)**2/8
    endpoints = [F(i,128) for i in range(129)]
    endpoints += [p for k in range(2,61) for p in (F(1,1<<k),1-F(1,1<<k))]
    maximum, reads, cases = 0., 0, 0
    for soft in endpoints:
        for mode in range(4):
            calls = []
            def observe(t):
                direction = (-1,1,(-1)**len(calls),(-1)**(t.numerator.bit_count()))[mode]
                calls.append(t)
                return max(0,min(1,shifted(soft,t) + direction*error))
            q = centered_coin(observe)
            reads = max(reads,len(calls))
            if 0 < q < 1:
                ratio = q*(1-soft)/((1-q)*soft)
                assert 1/(odds_factor*step) <= ratio <= odds_factor*step
            for p in {max(0,soft-F(1,1<<52)), min(1,soft+F(1,1<<52))}:
                if q:
                    assert p >= F(1,1<<26)
                if q < 1:
                    assert 1-p >= F(1,1<<26)
                loss = divergence(q,p)
                assert loss <= bound + 1e-12
                maximum = max(maximum,loss)
                cases += 1
    assert reads <= 19 and bound < .002619
    return cases,reads,maximum,bound


def interval_radii():
    rng = Random(221904)
    worst = 0.
    for _ in range(1000):
        left = rng.uniform(-4,4)
        width = rng.uniform(.01,2)
        right = left + width
        a = log1p(exp(left))
        b = log1p(exp(right))
        q = (b-a)/width
        p_left, p_right = 1/(1+exp(-left)), 1/(1+exp(-right))
        radius = divergence(q,p_left)
        assert abs(radius-divergence(q,p_right)) < 2e-13
        limit = log(cosh(width/4))
        assert radius <= limit + 1e-12
        worst = max(worst,radius/limit)
    assert .999 < worst <= 1+1e-12
    return worst


def opaque_signs():
    eps = CALIBRATION_ERROR
    low, high = F(1,2)-eps, F(1,2)+eps
    for numerator in range(1,40):
        for denominator in range(1,40):
            t = F(numerator, denominator)
            a,b = shifted(low,t), shifted(high,t)
            common = (a+b)/2
            assert b-a <= 2*eps and max(abs(a-common),abs(b-common)) <= eps
            if t==1:
                assert b-a == 2*eps
    cost = -log1p(-4*float(eps)**2)/2
    assert abs(cost-divergence(F(1,2),high)) < 2e-16
    rate = -log(2)-1.04*(log(.51+.49/256)+(1/10000+1/2000000)*log(256))
    crossover = sqrt(-expm1(-2*rate))/2
    assert eps < crossover < F(37,1000)
    # Beyond the crossover a strict band permits a true exponentially rare verifier failure.
    stronger = F(537,1000)
    delta = F(1,10000)
    assert divergence(F(1,2)+delta,stronger) > rate
    return 39**2,cost,crossover


if __name__ == "__main__":
    print("Hard and soft endpoint tests, maximum reads and observed/certified KL",calibration())
    print("Largest observed ratio to the sharp interval radius",interval_radii())
    print("Indistinguishable tilts, midpoint KL and native-exponent crossover",opaque_signs())
