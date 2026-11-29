"""Audit whole folded functions, the universal starting-word price, and the positive-noise cutoff."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source,forbid
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import fair_loss_mass
from odd_right_labels_for_conditioned_folded_sat_queries import (
    SharedRightCharacters, bounded_incompatibility_seed, local_word,
)


def seeds():
    rng = Random(56041)
    cases = [contradictory_source()]
    for missing in combinations(range(8),4):
        clauses = [forbid((1,2,3),v) for v in missing]
        clauses.extend(forbid((j,2*j+2,2*j+3),rng.randrange(8)) for j in (1,2,3))
        cases.append(clauses)
    # Proper five-regular sources with arbitrary signed collisions and simple scopes.
    for n in range(1,17):
        clauses = [forbid((i+1,n+1+(i+j)%n,2*n+1+(i+2*j)%n),rng.randrange(8))
                   for i in range(n) for j in range(5)]
        cases.append(clauses)
    checks = worst = 0
    for rows in cases:
        word = bounded_incompatibility_seed(rows)
        model = SharedRightCharacters(rows,word)
        assert not model.patched
        scopes = [tuple(sorted(map(abs,row))) for row in rows]
        count = sum(local_word(scope,word) not in model.allowed[scope] for scope in scopes)
        assert 7*count<=3*len(rows)
        checks += len(rows)
        worst = max(worst,F(count,len(rows)))
    return len(cases),checks,worst


def scalar_tables():
    values = range(1,8)
    affine = {sum(((b^(v&a).bit_count())&1)<<(v-1) for v in values) for a in range(8) for b in range(2)}
    reps = [min(x^shift for shift in affine) for x in range(128)]
    addresses = {r:i for i,r in enumerate(sorted(set(reps)))}
    assert len(addresses)==8
    line = sum(1<<(v-1) for v in (1,2,3))
    allowed = {sum(1<<(v-1) for v in values if (v&b).bit_count()%2==0) for b in values}|{127}
    nonlinear = computed = 0
    wave = [[(-1)**((x&beta).bit_count()%2) for x in range(128)] for beta in range(128)]
    for seed in range(256):
        signs = [(-1)**(((line&x).bit_count() + (seed>>addresses[reps[x]]))%2) for x in range(128)]
        coeffs = [sum(a*b for a,b in zip(row,signs)) for row in wave]
        assert all(not c or beta in allowed for beta,c in enumerate(coeffs))
        weights = {beta:F(c*c,128*128) for beta,c in enumerate(coeffs) if c}
        assert sum(weights.values())==1
        nonlinear += len(weights)>1
        auto = [F(sum(signs[x]*signs[x^d] for x in range(128)),128) for d in range(128)]
        for coordinate in range(3):
            for f in range(4):
                optional = [v for v in values if (f>>(v>>coordinate&1))&1]
                forced = 127^sum(1<<(v-1) for v in optional)
                target_sign = (-1)**(f&1)
                assert auto[forced]==-target_sign
                e = F(1,4)
                expected = sum(e**sum(bits)*(1-e)**(len(bits)-sum(bits))
                               *auto[forced^sum(bit<<(v-1) for v,bit in zip(optional,bits))]
                               for bits in product((0,1),repeat=len(optional)))
                by_support = sum(mass*wave[beta][forced]
                                 *(1-2*e)**sum((beta>>(v-1))&1 for v in optional)
                                 for beta,mass in weights.items())
                assert expected==by_support
                computed += 1
    return nonlinear,256*128,computed


def large_parameters():
    limit = F(101,100)
    assert 13**200<7**200*2**179 and 7**9>3**9*2**11
    assert F(7399,10000)*F(2200,1611)>F(129,128)
    for b in (25,26,32,48,64,128):
        t = 1<<b
        gap = 71*b+35
        a = b+gap*(t-1)
        j = 74*t//100
        assert limit*(F(j,t)+(1-F(j,t))/128)/8 < F(3,32)
        assert b+gap*j-7 >= F(7399,10000)*a
        if b==25:
            assert F(179,200)*50*10**9+7 < b+gap*j
        assert a//(128*35)>10**7
    mean = sum(i*mass for i,mass in enumerate(fair_loss_mass(15)))/30
    budget = 15*F(1,2**100)+200*F(1,2**25)
    assert budget < F(1,20000) and mean-F(3,32)>F(15,100000)
    assert mean-budget/2-F(2,20000)>F(3,32)
    return mean-F(3,32),budget


if __name__=="__main__":
    print("Proper starting inputs, checked old occurrences and largest incompatible fraction",seeds())
    print("Noncharacters, checked Fourier coefficients and direct positive-noise comparisons",scalar_tables())
    print("Fair native excess and signed sixty-site word error allowance",large_parameters())
