"""Independently enumerate the true flip symmetry and score the altered computed spectrum."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import log
from random import Random

from auditing_high_entropy_cold_samples_on_signed_sat_scopes import (
    IncidentThermalAudit, certified_bulk_upper, pair_score,
)
from check_computable_hot_multiplicities_and_exact_tracked_gibbs_draws import cells
from efficient_site_priors_at_a_sampled_thermal_loss_floor import StratifiedLossFloor, output, visible_span


def exact_local(rows, n, signs, weight):
    code = [output(rows,x)^signs for x in range(1<<n)]
    records = [(row,(signs>>i)&1) for i,row in enumerate(rows)]
    audit = IncidentThermalAudit(records,n)
    assert audit.independent_stars()
    masses = [weight.numerator**e.bit_count()*weight.denominator**(len(rows)-e.bit_count()) for e in code]
    total = sum(masses)
    beta = -log(float(weight))
    if weight == F(1,256):
        true = 1+(n*log(2)-log(total))/(len(rows)*beta)
        assert true < float(certified_bulk_upper(rows,signs))+1e-12
    checked = 0
    for j in audit.active:
        inc = audit.updates.incident[j]
        size = len(inc)
        hist,hot = Counter(),Counter()
        score = F(0)
        for e,mass in zip(code,masses,strict=True):
            misses = sum((e>>i)&1 for i in inc)
            hist[misses] += mass
            hot[misses] += 1
        for k in range(size+1):
            if 2*k <= size:
                assert hist[size-k] == hist[k]*weight**(size-2*k)
                checked += 1
            score += hist[k]*(k*k*pair_score(1,1,weight) +
                              2*k*(size-k)*pair_score(1,0,weight) +
                              (size-k)**2*pair_score(0,0,weight))/size**2
        true_down = F(sum(v for k,v in hist.items() if 2*k>size),total)
        hot_down = F(sum(v for k,v in hot.items() if 2*k>size),len(code))
        assert true_down <= weight/(1+weight) and hot_down >= F(1,4)
        gamma = (1-weight)/(1+weight)
        if gamma >= F(1,2):
            assert score/total <= gamma/(1+2*gamma)
    return checked


def tracked_vote():
    rows,gens = cells(4)
    n = 12
    model = StratifiedLossFloor(rows,n,0,visible_span(rows,gens),7,64,Random(734))
    records = [(r,0) for r in rows]
    audit = IncidentThermalAudit(records,n)
    assert audit.independent_stars()
    wt = F(1,256)
    gamma = (1-wt)/(1+wt)
    true_masses, fake_masses, down, pairs = [],[],[],[]
    for x in range(1<<n):
        e = output(rows,x)
        t = 256**(len(rows)-e.bit_count())
        true_masses.append(t)
        fake_masses.append(t*model.density(e))
        flags,score = 0,F(0)
        for j in audit.active:
            inc = audit.updates.incident[j]
            k = sum((e>>i)&1 for i in inc)
            d = len(inc)
            flags += 2*k > d
            score += (k*k*pair_score(1,1,wt)+(d-k)**2*pair_score(0,0,wt)
                      + 2*k*(d-k)*pair_score(0,1,wt))/d**2
        down.append(F(flags,len(audit.active)))
        pairs.append(score/len(audit.active))
    def observables(weights):
        z=sum(weights)
        return tuple(sum(w*v for w,v in zip(weights,values,strict=True))/z for values in (down,pairs))
    actual,wrong=map(observables,(true_masses,fake_masses))
    assert actual[0] <= F(1,257) < wrong[0]
    # This finite damaged law can be strongly biased; the asymptotic pair theorem uses sublinear entropy.
    assert actual[1] <= gamma/(1+2*gamma)
    return tuple(map(float,actual)),tuple(map(float,wrong))


def constants():
    w, u = F(1,256), F(255,257)
    entropy_floor = F(120,128*(1+59*128))*(F(1,4)-F(1,257))**2
    assert entropy_floor > F(75,10**7)
    cert = F(1,2)-F(3,8*128)+u**2047/2+F(1,8192)
    assert cert + F(12,10000) < F(49855,100000) < F(49995,100000)-F(12,10000)
    pair_gap = u/(128*(1+2*u))
    assert pair_gap-F(1,10000) > 2*F(12,10000)
    # The exact one-circuit partition gives an independent long-fundamental-row control.
    rows = [1<<j for j in range(127)] + [(1<<127)-1]
    for parity_bit in (0,1):
        z = ((1+w)/2)**128*(1+(-1)**parity_bit*u**128)
        truth = -log(float(z))/(128*log(256))
        assert truth <= float(certified_bulk_upper(rows,parity_bit))+1e-12
    return float(entropy_floor),float(cert),float(pair_gap)


if __name__ == "__main__":
    rows = [((1<<a)|(1<<b)) for a,b in combinations(range(4),2)]
    print("Signed K4 local multiplicity identities",
          sum(exact_local(rows,4,h,w) for h in range(64) for w in (F(1,256),F(1,3),F(3,4))),flush=True)
    print("True and tracked majority and two-row scores",tracked_vote(),flush=True)
    print("Genuine cold entropy floor per row, grid ceiling and pair gap",constants(),flush=True)
