"""Exact sign transfers, edited Boolean certificates and both actual physical row readouts."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from certified_moment_bounds_for_edited_ordinary_clauses import (
    anonymous_result, certify_old, integer_target, moment_upper, numbered_result,
    optimize_moments, psd_response, square_coefficients, subset_masks, uniform_word,
)
from check_recover_old_clauses_from_robust_reprints import print_rows
from finite_signed_triangle_rounding import ldlt_or_direction
from native_reprint_of_robust_matching_losses import raw_parity_rows, reprinted_clauses
from one_hidden_sign_class_on_simple_ternary_parities import cubic_population, parity_clauses, read_parities
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from signed_population_classes_on_robust_row_inputs import loss


def character(mask, bits):
    return (-1)**((mask & bits).bit_count())


def color_controls():
    mass = Counter()
    count = 0
    for positive in (False, True):
        weight = F(7 if positive else 1, 8*35)
        xi = 1 if positive else -1
        for chosen in combinations(range(7),4):
            signs = [1 if positive and j in chosen else -1 for j in range(7)]
            assert F(sum(signs),4) == xi-F(3,4)
            for j,sign in enumerate(signs):
                mass[j,sign] += weight
                count += 1
    assert set(mass.values()) == {F(1,2)}
    for rho in (F(0), F(1,8), F(3,4), F(99,100), F(1)):
        plus = (1+rho)/2
        assert plus/(1+rho) == F(1,2)
        for xi in (-1,1):
            p = 1/(1+rho) if xi == 1 else 0
            assert (1+rho)*(2*p-1) == xi-rho
    return count


def sample_controls():
    # Every balanced correction has the uniform signed-label law.
    weight = Counter()
    for bits in range(64):
        ones = [i for i in range(6) if bits >> i & 1]
        pool = ones if len(ones)>3 else [i for i in range(6) if i not in ones]
        flips = abs(len(ones)-3)
        for indices in combinations(pool, flips):
            result = bits ^ sum(1<<v for v in indices)
            assert result.bit_count()==3
            weight[result] += F(1,64*comb(len(pool),flips))
    assert set(weight.values()) == {F(1,20)} and len(weight)==20
    scopes = [sum(1<<i for i in e) for e in combinations(range(5),3)]
    events = 0
    for H in combinations(scopes,2):
        pool = [e for e in scopes if e not in H]
        options = tuple(combinations(pool,2))
        for x in range(32):
            ph = sum(character(e,x) for e in H)
            K = cubic_population(5,x.bit_count())
            assert F(sum(ph-sum(character(e,x) for e in B) for B in options),len(options)) == (ph-2*K)*F(10,8)
            events += 1
    return len(weight), events


def moment_controls():
    rng = Random(815229)
    checks = 0
    for n in (3,4,5):
        names = tuple(range(n))
        basis = subset_masks(n,2)
        for _ in range(7):
            direction = [rng.randint(-3,3) for _ in basis]
            square = square_coefficients(basis,direction)
            assert square[0]==8 and max(map(abs,square.values()))<=8
            coeff = {m:F(rng.randint(-2,2),32) for m in subset_masks(n,3) if m}
            for bits in range(1<<n):
                p = sum(v*character(m,bits) for m,v in zip(basis,direction))
                assert sum(v*character(m,bits) for m,v in square.items()) == F(8*p*p,sum(v*v for v in direction))
                assert moment_upper(coeff,square,1)>=sum(v*character(m,bits) for m,v in coeff.items())
                checks += 1
    basis = [0,1,2]
    moments = {0:F(1),1:F(1),2:F(1),3:F(-1)}
    factor, direction = psd_response(moments,basis,F(1,1024))
    assert 2 <= factor <= 2+F(1,1024)
    corrected = [[F(1) if i==j else moments[a^b]/factor for j,b in enumerate(basis)] for i,a in enumerate(basis)]
    assert ldlt_or_direction(corrected)[0] is not None
    norm = sum(a*a for a in direction)
    outcome = sum(moments[a^b]*direction[i]*direction[j] for i,a in enumerate(basis) for j,b in enumerate(basis))
    assert outcome/norm <= -1+F(1,1024)
    # The frustrated three pair terms have Boolean maximum 1 and elliptope maximum 3/2.
    weights = {3:-1,5:-1,6:-1}
    bound,value,mu,count = optimize_moments(range(3),weights,1,1,F(1,8),step_limit=400)
    assert F(3,2) <= bound < 3 and F(1) < value <= F(3,2) and value==-sum(mu[m] for m in weights)
    return checks,count


def edited_controls():
    rng = Random(922411)
    checked = 0
    for n in (4,5,6):
        names = tuple(range(1,n+2))
        universe = tuple(combinations(names[:-1],3))
        for _ in range(8):
            scopes = rng.sample(universe,min(5,len(universe)))
            old = list(parity_clauses({e:rng.choice((-1,1)) for e in scopes}))
            new = old.copy()
            new.pop(rng.randrange(len(new)))
            new[rng.randrange(len(new))] = (1,-2,n+1)
            new.append((3,n+1,-1))
            old_coeff, new_coeff = (integer_target(c,names) for c in (old,new))
            profiles = []
            for bits in range(1<<len(names)):
                word = {v:(bits>>i)&1 for i,v in enumerate(names)}
                losses = [loss(c,word) for c in (old,new)]
                for c,weights,v in zip((old,new),(old_coeff,new_coeff),losses):
                    assert sum(a*character(s,bits) for s,a in weights.items()) == len(c)-8*v
                assert abs(losses[1]-losses[0])<=3
                profiles.append(losses[1])
                checked += 1
            actual = certify_old(new,3)
            assert actual.lower==actual.upper==min(profiles)==loss(new,actual.word)
            assert loss(new,uniform_word(new))*8<=len(new)
    clauses = [tuple(sign*v for sign,v in zip(corner,(1,2,3))) for corner in product((-1,1),repeat=3)]
    clauses += [(2,-3,4),(-1,3,-4)]
    short = certify_old(clauses,3,accuracy=F(1,2),step_limit=8,enumerate_small=False)
    assert short.method=="Boolean moments" and short.iterations>=1
    assert short.lower<=1<=short.upper==loss(clauses,short.word)
    return checked, short.iterations


def rounding_controls():
    rng = Random(961)
    checks = 0
    for n in range(6,15):
        plant = rng.randrange(1<<n)
        for _ in range(24):
            population = [plant]*10+[rng.randrange(1<<n) for _ in range(3)]
            pair = lambda i,j: F(sum(character((1<<i)^(1<<j),x) for x in population),len(population))
            k = [cubic_population(n,(x^plant).bit_count()) for x in population]
            m = [F(n-2*(x^plant).bit_count(),n) for x in population]
            e2 = sum(t*t for t in m)/len(m)
            assert sum(t**3 for t in m)/len(m)<=e2
            assert abs(sum(k)/len(k)-sum(t**3 for t in m)/len(m))<=F(12,n)
            best = max(range(n), key=lambda i:sum(character((1<<i)^(1<<j),plant)*pair(i,j) for j in range(n)))
            aligned = sum((character(1<<best,plant)*(1 if pair(best,j)>=0 else -1)<0)<<j for j in range(n))
            d = (aligned^plant).bit_count()
            assert F(d,n)<=1-e2 and cubic_population(n,d)>=1-F(6*d,n)
            checks += 1
    eps, tau, lam = F(1,2**25), F(1,2**24), F(1,2**22)
    assert 14*(eps+8*tau)/(1-tau)+7*lam < F(1,2**15)
    tau = F(1,256)
    assert F(1,4)+13*(eps+8*tau)+6*lam*(1+tau)<F(3,4)*(1-tau)
    return checks


def physical_controls():
    # One member of a parity quartet is retained and changes one of its names in a replacement.
    old = list(parity_clauses({(1,2,3):1}))[:1]
    old[0] = (old[0][0],-old[0][1],4)
    try:
        read_parities(old)
    except ValueError:
        pass
    else:
        raise AssertionError("the edited formula should have a broken quartet")
    lift = RobustMatchingLift(old,13)
    raw, interval, center = numbered_result(raw_parity_rows(lift),3)
    assert raw.lower==raw.upper==0 and center==sum(interval)/2 and interval[1]-interval[0]<F(1,1<<21)
    yielded = []
    for decorated,unsigned in ((False,True),(True,False)):
        seen = 0
        def actual_rows():
            nonlocal seen
            for row in print_rows(reprinted_clauses(lift),2*lift.fibers,decorated,73,unsigned):
                seen += 1
                yield row
        ans, physical, middle = anonymous_result(actual_rows(),3)
        assert ans.lower==ans.upper==0 and middle==sum(physical)/2 and physical[1]-physical[0]<F(1,1<<25)
        assert seen==4*(25 if decorated else 19)*4*len(lift.base)
        yielded.append(seen)
    all_corners = [tuple(sign*v for sign,v in zip(s,(1,2,3))) for s in product((-1,1),repeat=3)]
    frustrated = RobustMatchingLift(all_corners+[(1,-2,4)],13)
    unsat, bracket, mid = numbered_result(raw_parity_rows(frustrated),3,step_limit=8,enumerate_small=False)
    assert unsat.method=="Boolean moments" and unsat.lower==unsat.upper==1 and mid==sum(bracket)/2
    return (4*len(lift.base),4*len(frustrated.base)),yielded


if __name__=="__main__":
    print("fair color entries",color_controls())
    print("balanced laws and ghost conditional expectations",sample_controls())
    print("Boolean square values and frustrated moment rounds",moment_controls())
    print("literal edited words and budgeted moment rounds",edited_controls())
    print("planted pair-row handoffs",rounding_controls())
    print("actual numbered, scrambled unsigned bare and signed decorated rows",physical_controls())
