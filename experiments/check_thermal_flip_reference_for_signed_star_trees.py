"""Exact native slope, signed-balance and truncated reference tests for the tree moment bound."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import lcm, prod

from check_sat_loss_at_five_row_junctions import clause_weight, print_native


def native_slopes():
    t = F(1,2**256)
    c = 19*F(15,16)-F(60,3571320)
    maximum = []
    entries = 0
    for decorated in (False,True):
        weights = {bits:clause_weight(bits,t,decorated) for bits in product((0,1),repeat=3)}
        ratios = []
        for i in range(3):
            for bits in weights:
                if bits[i]:
                    continue
                changed = list(bits)
                changed[i] = 1
                ratios.append(weights[tuple(changed)]/weights[bits])
                entries += 1
        assert min(ratios) >= 1
        top = t*max(ratios)
        assert 0 < top < F(267,1000)
        maximum.append(float(top))
    assert F(267,1000)**10*2**19 < 1
    assert 60*(256-F(19,10)) < 856*c and c > 17
    theta,delta = F(1,2**856),F(1,2**864)
    assert 17*theta-(864+2+19)*delta > F(1,2**853)
    return entries, maximum, c, (856,864,853)


def balanced_raw_odds():
    base = [(5,1,-2),(-5,2,3),(5,-3,4),(-5,-4,1)]
    original = base+[tuple(-z for z in c) for c in base]
    comparisons, averages, printed = 0,0,0
    for decorated in (False,True):
        _,_,blocks = print_native(original,decorated)
        stride = 7 if decorated else 5
        received = [tuple(b[stride*i][2] for i in range(3)) for b in blocks]
        assert received == original
        printed += sum(map(len,blocks))
        tally = Counter(x for row in received for x in row)
        assert all(tally[j] == tally[-j] == 2 for j in range(1,5))
        for t in (F(1,2),F(1,8),F(1,2**256)):
            wt = {x:clause_weight(x,t,decorated) for x in product((0,1),repeat=3)}
            rho = max(wt[k[:i]+(1,)+k[i+1:]]/w for k,w in wt.items()
                      for i in range(3) if k[i] == 0)
            scale = lcm(*(x.denominator for x in wt.values()))
            ints = {x:int(w*scale) for x,w in wt.items()}
            raw = [prod(ints[tuple((x >> (abs(v)-1) & 1) ^ (v<0) for v in row)]
                        for row in received) for x in range(32)]
            powers = [rho**(2*k) for k in range(5)]
            for x,e in product(range(32),range(16)):
                assert raw[x]*powers[e.bit_count()].denominator <= raw[x^e]*powers[e.bit_count()].numerator
                comparisons += 1
            # Independent rare flips conditioned on a fixed family of overlapping support sets.
            for theta in (F(1,4), F(1,3), F(1,2)):
                original_noise = {e:theta**e.bit_count()*(1-theta)**(4-e.bit_count()) for e in range(16)}
                for minimum in (0,1):
                    noise = {e:v for e,v in original_noise.items() if
                             all((e & mask).bit_count() >= minimum for mask in (3,6,12))}
                    g = sum(noise.values())
                    assert g > 0 and sum(v*e.bit_count() for e,v in noise.items()) <= 4*theta
                    tilted = [sum(p*raw[x^e] for e,p in noise.items())/g for x in range(32)]
                    assert sum(tilted) == sum(raw)
                    # This exact majorization check verifies the direction of the entropy comparison.
                    old_sorted,new_sorted = sorted(raw,reverse=True),sorted(tilted,reverse=True)
                    assert all(sum(new_sorted[:j]) <= sum(old_sorted[:j]) for j in range(1,33))
                    averages += 1
    return printed, comparisons, averages


def tilted_atoms():
    theta = F(1,3)
    masks = (0b000111,0b011100,0b110001)
    nu = {e:theta**e.bit_count()*(1-theta)**(6-e.bit_count()) for e in range(64)}
    good = {e:w for e,w in nu.items() if all((e&m).bit_count() >= 1 for m in masks)}
    g = sum(good.values())
    assert 0 < g < 1
    checked = 0
    for m in masks:
        pivots = [i for i in range(6) if m >> i & 1]
        other = [i for i in range(6) if not (m >> i & 1)]
        for shift in range(8):
            for pattern in range(16):
                def tag(e):
                    v = 0
                    for j,(i,k) in enumerate(zip(pivots,other)):
                        form = 1 << i
                        if pattern >> j & 1:
                            form ^= 1 << k
                        if pattern & 8:
                            form ^= 1 << other[(j+1)%3]
                        v |= ((e&form).bit_count()%2) << j
                    return v ^ shift
                mass = Counter()
                for e,p in good.items():
                    mass[tag(e)] += p/g
                assert all(g*v <= theta*(1-theta)**2 for v in mass.values())
                checked += len(mass)
    return g,checked


def variational_checks():
    # Exact exponentiated Jensen comparison for deliberately mismatched rare tails.
    lifts = 0
    for p,q,s in product((F(1,8),F(1,3),F(1,2),F(5,8)), repeat=3):
        C = p*p/q + (1-p)**2/(1-q)
        den = s.denominator
        factor0 = p*p/(q*s)
        factor1 = (1-p)**2/((1-q)*(1-s))
        assert C**den >= factor0**s.numerator*factor1**(den-s.numerator)
        lifts += 1
    return lifts


if __name__ == "__main__":
    print("Native slopes, scaled maxima, rank coefficient and certified binary powers",native_slopes())
    print("Printed native rows, energy comparisons and conditioned permutation mixtures",balanced_raw_odds())
    print("Truncated reference mass and affine common atoms",tilted_atoms())
    print("Exact reverse-moment variational comparisons",variational_checks())
