"""Verify prefix noise laws, bounded-degree decoding, and the finite-population charge."""

from collections import Counter
from fractions import Fraction as F
from math import ceil, expm1, log, log1p, prod
from random import Random

from bounded_occurrence_sixty_site_measurements_on_a_block_expander import BlockMeasurements
from rounding_noisy_conditionals_on_cold_sat_row_bases import COLD, ERROR, lower_interval_coin
from soft_sixty_site_measurements_on_the_cold_sat_exterior import reference_scopes, referenced_word
from synthesizing_pauli_clause_updates import parity


def prefix_channels():
    rng = Random(361554)
    counts = 0
    rows = [1,7,10,12,13]
    scopes = [3,6,12,9]
    for gauge in range(8):
        for copies in (1,2,24):
            theta = COLD**copies/(1+COLD**copies)
            hot = [rng.randrange(3) for _ in range(16)]
            hot[0] = 2
            target = [d*COLD**sum(parity(row&(x^gauge)) for row in rows)
                      for x,d in enumerate(hot)]
            z = sum(target)
            def visit(k, weights, transcript, rounded_mass):
                nonlocal counts
                p_exact = sum(weights)/z
                assert rounded_mass*(1-2*ERROR)**k <= p_exact
                if k == len(scopes):
                    expected = sum(t*prod((theta if parity(mask&(x^gauge)) != bit else 1-theta)
                                           for mask,bit in zip(scopes,transcript,strict=True))
                                   for x,t in enumerate(target))/z
                    assert p_exact == expected
                    return
                m = scopes[k]
                p = sum(w for x,w in enumerate(weights) if parity(m&(x^gauge)))/sum(weights)
                # A positive plus a negative ordinary factor changes the total but leaves the marginal alone.
                neutral = [w*COLD**(parity(m&x)+(1^parity(m&x))) for x,w in enumerate(weights)]
                assert sum(neutral)==COLD*sum(weights)
                noisy = theta+(1-2*theta)*p
                report = max(0,min(1,p+rng.choice((-ERROR,ERROR))))
                coin = lower_interval_coin(theta+(1-2*theta)*report,(1-2*theta)*ERROR)
                for b,q in enumerate((1-coin,coin)):
                    child = [w*(theta if parity(m&(x^gauge)) != b else 1-theta) for x,w in enumerate(weights)]
                    assert sum(child)/sum(weights) == (noisy if b else 1-noisy)
                    if q:
                        visit(k+1,child,transcript+[b],rounded_mass*q)
                counts += 1
            visit(0,target,[],F(1))
    return counts


def block_controls():
    rng = Random(863190)
    results = []
    for n in (122,167,488):
        chart = BlockMeasurements(n)
        degrees = Counter(j for row in chart.scopes for j in range(chart.covered) if row>>j&1)
        assert max(degrees.values()) <= 69 and set(row.bit_count() for row in chart.scopes)=={60}
        assert len(chart.scopes)*122 == 131*chart.covered
        full = (1<<chart.covered)-1
        bases = [rng.getrandbits(chart.covered) for _ in range(2)]
        cases = [(), (2,), (chart.covered,), (0,chart.covered,chart.covered+1)]
        for noise in cases:
            bad = set(noise)
            def outputs(x):
                labels = [parity(m&x)^int(i in bad) for i,m in enumerate(chart.scopes)]
                values = list(chart.candidates(labels))
                return [min(z^x,(z^x)^full) for z in values]
            base = outputs(0)
            assert all(outputs(x) == base for x in bases)
            distance = min(min(z.bit_count(),chart.covered-z.bit_count()) for z in base)
            assert distance <= 50000*len(noise)
            if noise == (2,):
                assert distance == 60
            results.append((n,len(noise),distance))
    return results


def direct_reference():
    rng = Random(2123400)
    ref = (1<<59)-1
    sites,scopes = reference_scopes(200,ref)
    for errors in ([],[0],[18,20,111]):
        x = rng.getrandbits(200)
        labels = [parity(m&x) ^ int(i in errors) for i,m in enumerate(scopes)]
        y = referenced_word(sites,labels)
        oriented = x ^ (((1<<200)-1) if parity(ref&x) else 0)
        assert ((y^oriented)&~ref).bit_count()==len(errors)
    n = 1<<12
    tau = F(1,257)
    u = float(1-2*tau)
    # Squared contrast for matching pairs in the first and second halves of a path.
    second = (n+2*sum((n-d)*u**(2*d) for d in range(1,n)))/n**2
    assert second <= (1+u*u)/(n*(1-u*u))
    return second


if __name__ == "__main__":
    c = -log(2)-1.04*(log(.51+.49/256)+(1/10000+1/2000000)*log(256))
    base = -log1p(-2*float(ERROR))
    single = log1p(float(COLD**24/(1+COLD**24))*expm1(122))
    copies = ceil((122*50000+20)/log(256))
    assert c - base - single > .0002374 and copies == 1100059
    assert c - (131/122)*(base+1e-8) > .0000755
    print("Exact recursive noisy-observation checks and path squared contrast",prefix_channels(),direct_reference())
    print("Names, measurement errors and smallest output distance",block_controls())
    print("Native exponent, shared-reference noise charge and bounded-layout copies",c,single,copies)
