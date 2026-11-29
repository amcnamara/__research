"""Check budget constants and adversarial rational responses on every ordinary tilt used by the reader."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import exp, expm1, log, log1p, sqrt

from ordinary_odds_reads_on_noisy_replica_sat_measurements import COPIES, LAST, odds_read, tilted_probability
from rounding_noisy_conditionals_on_cold_sat_row_bases import ERROR


def relative_log(q,p):
    return [(float(x),log(float(x/y))) for x,y in ((q,p),(1-q,1-p)) if x]


def all_reports():
    tau = LAST**COPIES/(1+LAST**COPIES)
    points = {F(0), F(1), F(1,2)}
    for k in range(-75,76):
        for factor in (F(1),F(5,4),F(7,4)):
            odds = F(2)**k*factor
            points.add(odds/(1+odds))
    for b in (F(1,25),F(1,17),F(1,2)):
        for j in (-2,-1,0,1,2):
            for shift in (-ERROR,0,ERROR):
                p = tilted_probability(b+shift,LAST**j)
                points.update((p,1-p))
    usage = Counter()
    worst = 0
    for p in points:
        target = tau+(1-2*tau)*p
        true = {j:tilted_probability(p,LAST**(-j)) for j in range(-2,3)}
        for errors in product((-ERROR,ERROR),repeat=5):
            def reply(history,scope,j):
                return min(1,max(0,true[j]+errors[j+2]))
            q,used,kind = odds_read([],None,reply)
            logs = relative_log(q,target)
            cost = sum(mass*value for mass,value in logs)
            assert len(used)<=5 and max(abs(v) for _,v in logs)<.033 and cost<.00001931
            usage[kind] += 1
            worst = max(worst,cost)
    return len(points),dict(usage),worst


def constants():
    w = float(LAST)
    minimum = (1.04*.998-2e-6)*(1-2e-8)
    lam = 2*w/(1+w*w)
    a = 13.5*log(1/lam)-2*log(1/w)
    noise = w**24/(1+w**24)
    tail = 32e-6-140*log1p(exp(32-a))-log1p(noise*expm1(32))
    majority = .0000298*minimum-140*log1p(exp(-a))
    assert min(majority,tail)>.00003092
    assert min(majority,tail)-.000022-.000004 > .0000049
    p = .00023+2e-8
    generalizes = p*log(p/.49)+(1-p)*log((1-p)/.51)-log(2)/(1.04*.998-2e-6)
    assert generalizes>.00337 and .0001+128.e-6/minimum<.00023
    eps,b = float(ERROR),.04
    v = 1/(1+sqrt(1/w))-3*eps
    theta = eps/(v*(1-v))
    bound = (b+eps)/(1-b-eps)*exp(theta)
    far = bound/(1+bound)
    bounds = (eps**2/(2*(b-eps)*(1-b+eps)), log1p((.5+eps)/(.5-eps)*w*w)-log1p(-noise),
              far * theta**2/2)
    assert theta<.023 and far<.04212 and max(bounds)<.00001931
    return minimum,majority,tail,generalizes,bounds


if __name__=="__main__":
    print("Retained density, majorities, defects, original generalization and three read costs",constants())
    print("Base probabilities, exact perturbation schedules and observed KL maximum",all_reports())
