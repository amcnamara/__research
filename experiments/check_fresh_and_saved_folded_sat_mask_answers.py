"""Exactly compare a freshly sampled answer with a bit saved at each folded mask name."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, prod

from check_folded_mask_queries_on_the_signed_compact_sat_source import parity, spectrum
from query_degree_bounds_for_the_folded_compact_sat_verifier import (
    CUTOFF, ETA, G, H, noise_bound, repeated_collision,
)


@cache
def two_banks(a,b):
    def tails(p):
        mass = [comb(15,j)*p**j*(1-p)**(15-j) for j in range(16)]
        return [sum(mass[k:]) for k in range(1,16)]
    return sum(x*y for x,y in zip(tails(a),tails(b)))/30


def legal_completions(mean):
    for signs in product((-1,1),repeat=4):
        weight = prod((1+v*m)/2 for v,m in zip(signs,mean))
        if weight:
            yield weight,signs+tuple(-v for v in reversed(signs))


def pair_price(mean, forced, e):
    optional = forced ^ 7
    cost = alias = F(0)
    for noise in range(8):
        if noise & forced:
            continue
        hits = noise.bit_count()
        p = e**hits*(1-e)**(optional.bit_count()-hits)/8
        for raw in range(8):
            second = raw ^ forced ^ noise
            cost += p*(1+mean[raw])*(1+mean[second])/4
            alias += p*(min(raw,7^raw)==min(second,7^second))
    return cost,alias


def tiny_bank_comparison():
    # Read either of the first two signs with independent equal probabilities.
    # Means per legal raw mask have degree one. The saved random tables can have degree three.
    mean = tuple(F((-1)**(x&1)+(-1)**((x>>1)&1),2) for x in range(8))
    laws = list(legal_completions(mean))
    assert sum(w for w,_ in laws)==1 and len(laws)==4
    assert sum(w*spectrum(tuple((1-v)//2 for v in table)).get(7,0)**2 for w,table in laws)==F(1,8)
    differences = large = 0
    examples = []
    for forced in range(8):
        for e in (F(0),F(1,1<<25),F(1,8)):
            fresh = [pair_price(mean,f,e) for f in (forced,7^forced)]
            tables = [(w,[pair_price(t,f,e)[0] for f in (forced,7^forced)]) for w,t in laws]
            for b in (0,1):
                saved = sum(w*probs[b] for w,probs in tables)
                assert abs(saved-fresh[b][0]) <= fresh[b][1]
                differences += (saved!=fresh[b][0])
            stored_optimum = sum(w*two_banks(*probs) for w,probs in tables)
            fresh_optimum = two_banks(fresh[0][0],fresh[1][0])
            # Cross-slot aliases can persist even when within-pair aliases have vanished.
            if e==0 and all(alias==0 for _,alias in fresh) and stored_optimum!=fresh_optimum:
                large += 1
                examples.append((forced,stored_optimum,fresh_optimum))
    assert differences and large and any(s<f for _,s,f in examples)
    return differences,large,[(i,float(s),float(f)) for i,s,f in examples]


def large_oracle_certificates():
    # Bound aliases without constructing 2^(7^u). All terms decrease for u>=5.
    u = 5
    alias = F(2,2**(2**u)) + 30*F(1,2**(3**u)) + comb(60,2)*F(2,2**(7**u))
    assert alias < F(1,10**8)
    _, c = repeated_collision(10**10)
    degree = 10**8
    margin = H-CUTOFF-55*ETA-noise_bound(degree,1)-G*degree**2*c-alias
    assert margin > F(1,20000)
    huge = 1<<89000
    huge_margin = H-CUTOFF-55*ETA-noise_bound(huge,50)-G*F(1,2**500)-alias
    assert huge_margin > F(1,10000)
    # sum w_a^2 <= 8*2^-N for N=7^u legal raw bits
    assert min(margin,huge_margin)**2/4 > F(1,10**10)
    print("fresh vs stored mean-law margin after every transfer and alias cost",
          float(margin),float(huge_margin),flush=True)


if __name__=="__main__":
    print("different pair prices and distinct optimized bank prices at zero within-slot alias",
          tiny_bank_comparison(),flush=True)
    large_oracle_certificates()
