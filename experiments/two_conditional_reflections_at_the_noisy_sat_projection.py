"""Nonlocal reflections in the received Gibbs conditional distributions.

Use the exact conditional law and enumerate adaptive auxiliary labels on
small signed matrices. On both numbered SAT prints sample the first reflected
word without enumerating its affine fiber.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import sqrt
from random import Random

from affine_heat_bath_on_received_signed_marks import AffineMarkBath
from check_genuine_hot_sat_rows_and_one_cold_temperature import ln
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from check_whole_retained_fibers_at_the_sat_temperature_transition import signed_stars
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import HardEquations
from included_rows_at_one_common_sat_temperature import grid_weight
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from shortened_currents_and_sampled_star_equations import near_square_sample
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import parity


def margins():
    # The truncated path begins at least .00049 above hot in inverse temperature.
    span = ln(grid_weight(2777) / grid_weight(2778))[0]
    assert span > F(13,10**4)
    eta, floor = F(49,10**5), F(1,10**4)
    assert 1-1/(1+eta) > floor
    assert -F(21,10**6)+F(22,1000)*F(51,10**5) < -F(9,10**6)
    miss, mid, high = F(8,1000), F(11,1000), F(14,1000)
    deviation = F(99,10**5)
    assert miss+deviation+F(2,1000) < mid
    assert mid+deviation < high
    assert deviation**2/(2*(1+deviation/3)) > F(4,10**7)
    assert F(1,1000)/3 > F(4,10**7)
    assert ln(F(5,3))[0] > F(1,2)
    print("uniform rate coefficient", float(deviation**2/(2*(1+deviation/3))))


def errors(rows, x):
    return tuple(parity(x&r)^b for r,b in rows)


def schedules(fault, weight, adaptive):
    # A history contains row, conditional test probability and flag.
    m = len(fault)

    def extend(transcript, prob):
        j = len(transcript)
        if j >= (2*m if adaptive else m):
            yield transcript, prob
            return
        if adaptive:
            i = j if j<m else (j-m+transcript[0][2]) % m
            rate = F(1 + (sum(v for _,_,v in transcript)+j) % 3, 4)
        else:
            i, rate = j, 1-weight
        hit = rate*(not fault[i])
        for result,p in ((0,1-hit),(1,hit)):
            if p:
                yield from extend(transcript+((i,rate,result),), prob*p)
    yield from extend((), F(1))


def classify(transcript, fault, rho):
    # Recover the law of a private threshold bit from each hit interval.
    low = [F(0)]*len(fault)
    prob = [None]*len(fault)
    for i,rate,outcome in transcript:
        if prob[i] is not None:
            continue
        end = low[i]+(1-low[i])*rate
        if outcome:
            prob[i] = max(F(0), min(end,rho)-low[i])/(end-low[i])
        else:
            low[i] = end
    posterior = F(1)
    for f,u,v in zip(fault, low, prob):
        if v is None:
            if f:
                posterior *= 1/(1-u)
            assert u >= rho
        else:
            assert not f
    return tuple(v or F(0) for v in prob),posterior


def reflect(psi, law, block):
    # Amplitudes are stored as a ratio against square root of the stationary law.
    den, num = Counter(), Counter()
    for key,p in law.items():
        den[key[block]] += p
        num[key[block]] += p*psi[key]
    return {i: 2*num[i[block]]/den[i[block]] - a for i,a in psi.items()}


def exact_tests():
    history_count = fibers = price_tests = differences = 0
    maxima = F(0)
    for signs, adaptive in product(product((0,1),repeat=3), (False,True)):
        # Include a frustrated triangle along with signs admitting a perfect word.
        rows = list(zip((1,2,3),signs))
        w, ratio = F(1,4), F(17,16)
        law = {}
        by_tag = defaultdict(dict)
        event = {}
        for x in range(4):
            fault = errors(rows,x)
            current = w**sum(fault)
            event[x] = int(fault[0]+fault[2] == 0)
            reconstructed = Counter()
            for tag,pr in schedules(fault,w,adaptive):
                law[x,tag] = pr*current
                bits, adjust = classify(tag,fault,F(3,8))
                by_tag[tag][x] = adjust*current
                assert (x,tag) in law
                history_count += 1
                for vector in product((0,1), repeat=3):
                    prob = pr
                    for b,s in zip(vector,bits):
                        prob *= s if b else 1-s
                    reconstructed[vector] += prob
            for vector,p in reconstructed.items():
                wanted = F(1)
                for b,f in zip(vector,fault):
                    u = F(3,8)*(1-f)
                    wanted *= u if b else 1-u
                assert p == wanted
        z = sum(law.values())
        law = {k:v/z for k,v in law.items()}

        # Check both actual conditional reflections and their disturbance.
        bias = sum(p*event[x] for (x,t),p in law.items())
        D = {k:event[k[0]]-bias for k in law}
        current = {k:F(1) for k in law}
        assert reflect(current,law,0) == reflect(current,law,1) == current
        assert reflect(D,law,0) == D
        RD = reflect(D,law,1)
        charge = sum(law[i]*(D[i]-RD[i])**2 for i in law)
        total = F(0)
        for t, weights in by_tag.items():
            fibers += 1
            zt = sum(weights.values())
            pt = sum(law[x,t] for x in weights)
            assert all(law[x,t]/pt == v/zt for x,v in weights.items())
            p = sum(v*event[x] for x,v in weights.items())/zt
            total += pt*p*(1-p)
        assert charge == 4*total

        # Previous Gibbs input, loaded with the destination row probabilities.
        old = {(x,t):ratio**sum(errors(rows,x)) for x,t in law}
        reflected = reflect(old,law,1)
        norm = lambda f: sum(law[i]*v*v for i,v in f.items())
        assert norm(old) == norm(reflected) == norm(reflect(reflected,law,0))
        if adaptive:
            continue
        tv = F(0)
        for t, weights in by_tag.items():
            assert len(set(weights.values())) == 1
            size = len(weights)
            for x in weights:
                mean = F(0)
                dephased = F(0)
                for y in weights:
                    dephased += old[y,t]**2 * (F(2,size)-int(x==y))**2
                    for z0 in weights:
                        coin = (2*old[y,t]-old[x,t])*(2*old[z0,t]-old[x,t])/6
                        assert 0 <= coin <= 1
                        mean += coin
                        price_tests += 1
                assert 6*mean/(size*size) == reflected[x,t]**2
                tv += law[x,t]*abs(dephased-reflected[x,t]**2)
        tv /= 2*norm(old)
        differences += (tv > 0)
        maxima = max(maxima,tv)
    print("positive histories, conditionals, exact tickets", history_count,fibers,price_tests)
    print("dephasing changes joint law",differences,"maximum TV",maxima)
    assert differences == 8


def missed_restrictions():
    w = F(1,5)
    # Without a mark, the true law has weights 1 and w/(1-r).
    rate = F(2,5)
    weights = [(1-rate), w]
    assert weights[1]/sum(weights) == F(1,4)
    # Conversely two opposite signed copies have constant residual even if
    # neither row is ever tried, and uniform posterior remains exact.
    assert all(sum(errors(((1,0),(1,1)),x)) == 1 for x in range(2))
    # Residual perturbation of an odd triangle on the original three distinct masks.
    for x in range(4):
        assert sum(errors(((1,0),(2,0),(3,1)),x)) in (1,3)
    print("one bit unflagged true vs uniform", F(1,4), F(1,2))


def energy(rows, x):
    return sum(errors(rows,x))


def positive_radicand(a,b,r):
    # Test a + b*sqrt(r) >= 0 without rounding.
    if a >= 0:
        return b >= 0 or a*a >= b*b*r
    return b >= 0 and b*b*r >= a*a


def ticket(rows, x, y, z, ratio, rng):
    # (2f(y)-f(x)) (2f(z)-f(x)) / 6 with f(v)=ratio^(E(v)/2).
    u,v,t = (energy(rows,a) for a in (x,y,z))
    a = b = F(0)
    for k,c in ((v+t,4), (v+u,-2), (t+u,-2), (u+u,1)):
        if k&1:
            b += c*ratio**(k//2)
        else:
            a += c*ratio**(k//2)
    assert positive_radicand(a,b,ratio) and positive_radicand(6-a,-b,ratio)
    # A finite replay uses a single 96-bit random threshold rounded down.
    return positive_radicand(a - 6*F(rng.getrandbits(96),1<<96), b,ratio)


def reflected_word(rows, space, ratio, rng):
    for attempts in range(1, 501):
        x,y,z = (space.draw(rng) for _ in range(3))
        if ticket(rows,x,y,z,ratio,rng):
            return x,attempts
    raise AssertionError("conditional reflection rejection cap")


def conditional_check(space, rows, ratio):
    # Enumerate the whole realized small fiber independently in Q(sqrt(ratio)).
    terms = []
    for mask in range(1 << len(space.basis)):
        word = space.particular ^ row_sum(space.basis,mask)
        u = energy(rows,word)
        t = ratio**(u//2)
        terms.append((t,0) if u%2 == 0 else (0,t))
    n = len(terms)
    center_a = 2*sum(F(a) for a,_ in terms)/n
    center_b = 2*sum(F(b) for _,b in terms)/n
    z = sum(a*a+b*b*ratio for a,b in terms)
    total_a = total_b = tv_a = tv_b = F(0)
    for a,b in terms:
        x,y = center_a-a, center_b-b
        total_a += x*x+y*y*ratio
        total_b += 2*x*y
        delta = (x*x+y*y*ratio - (1-F(4,n))*(a*a+b*b*ratio) - 4*z/(n*n))
        sign = 1 if positive_radicand(delta,2*x*y,ratio) else -1
        tv_a += sign*delta
        tv_b += sign*2*x*y
    assert total_a == z and total_b == 0
    if tv_a or tv_b:
        assert positive_radicand(tv_a,tv_b,ratio)
        assert not positive_radicand(-tv_a,-tv_b,ratio)
    return float(tv_a/(2*z)) + float(tv_b/(2*z))*sqrt(float(ratio))


def native_run(decorated):
    # Same numbered print and noisy observation law as the published endpoint test.
    rng = Random(221338 + decorated)
    packets = print_native(signed_stars(),decorated)[2]
    printed, _ = transformed([r for block in packets for r in block],rng)
    source, kind, mapping = recover_printed_junctions(printed)
    checks = SignedFourChecks(source)
    names = {v:j for j,v in enumerate(checks.sites)}
    masks = [sum(1 << names[abs(v)] for v in checks.slots[p]) for p in checks.pivots]
    target = odd_target(checks.model.rows,checks.pivots)
    _,keep = near_square_sample(masks,len(names),rng)
    bad = rng.randrange(len(keep))
    rows = tuple((masks[i], (target >> i & 1)^(j==bad)) for j,i in enumerate(keep))
    size = len(rows)
    hot,cold = grid_weight(2777),grid_weight(2778)
    ratio = hot/cold
    assert size == 64 and ratio**size < F(25,9)
    # Original rule uses four-site comparisons. Grant its generic affine
    # update on these actual retained 60-site masks.
    counts = defaultdict(lambda:[0,0])
    for mask,sign in rows:
        counts[mask][sign] += 1
    bath = AffineMarkBath(len(names), counts, cold)

    for trials in range(1,50001):
        equations = [(r,b^int(rng.randrange(hot.numerator+hot.denominator)<hot.numerator))
                     for r,b in rows]
        hit = HardEquations(equations,len(names),(1<<size)-1)
        if hit.particular is not None:
            incoming = hit.draw(rng)
            break
    else:
        raise AssertionError("finite hot input rejection cap")
    # At most one conditional load, independent of the reflection rejections.
    marked = sum((int(not miss and rng.randrange(cold.denominator)>=cold.numerator)) << i
                 for i,miss in enumerate(errors(rows,incoming)))
    space = HardEquations(rows,len(names),marked)
    assert space.particular is not None
    print('realized fiber conditional TV',conditional_check(space,rows,ratio))
    x,tries = reflected_word(rows,space,ratio,rng)
    card = 1 << len(space.basis)
    dephased = incoming
    if rng.randrange(card*card) < 4*(card-1):
        dephased ^= row_sum(space.basis, rng.randrange(1,card))
    affine = space.draw(rng)
    honest_bath = bath.step(incoming,rng)
    assert bath.failures(incoming) == energy(rows,incoming)
    for word in (incoming,x,dephased,affine):
        assert all(not miss for i,miss in enumerate(errors(rows,word)) if marked>>i & 1)
    result = []
    for word in (incoming,x,dephased,affine,honest_bath.word):
        score,raw = checks.round_word({v:1+2*(word>>i & 1) for v,i in names.items()})
        physical = _physical_word(printed,source,kind,mapping,raw,score)
        assert literal_score(printed,physical)==literal_score(source,raw)==score
        result.append((energy(rows,word),score))
    print("native control",len(printed),"trials, marks, fiber, proposals",
          trials,marked.bit_count(),card,tries,"(received, physical)",result)


if __name__ == "__main__":
    margins()
    exact_tests()
    missed_restrictions()
    for kind in (False,True):
        native_run(kind)
