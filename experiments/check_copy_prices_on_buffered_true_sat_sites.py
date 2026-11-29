"""Test full-word copy prices with the private frame discarded, including both native printers."""

from fractions import Fraction as F
from itertools import product
from math import comb, isqrt
from random import Random

from canceling_unobserved_star_components_in_activity_polynomials import fundamental
from check_private_frames_and_last_cell_native_passage import socket_fixture
from check_unconditioned_three_occurrence_native_sources import literal_score
from cold_parity_prefixes_on_hidden_signed_ladders import weighted_choice
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL, HardEquations
from included_rows_at_one_common_sat_temperature import grid_weight
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms, binomial_imbalance_cap


def error_count(records,word):
    return sum(((r&word).bit_count()%2)^h for r,h in records)


def posterior(odds,rare):
    return odds*rare/(1-rare+odds*rare)


def exact_marginals():
    records = ((3,0),(6,1),(24,1),(40,0),(48,1))
    program = BufferedSitePrograms(records,6,2)
    events = tests = 0
    for w,x in product((F(2,3),F(1,4),grid_weight(COLD_CELL)),(F(0),F(1,17),F(1,2))):
        mixed = [F(0)]*64
        direct = [F(0)]*64
        base = [F(0)]*64
        for g in range(64):
            odds = program.sector_odds(g,w)
            baseline = [y for y in range(64) if not (y^g)&program.pinned]
            masses = [w**error_count(records,y) for y in baseline]
            shifted = [w**error_count(records,y^program.centers) for y in baseline]
            assert shifted==[p*odds for p in masses]
            normal = sum(masses)
            bit = posterior(odds,x)
            for y,p in zip(baseline,masses):
                base[y] += p/(normal*64)
                mixed[y] += p*(1-bit)/(normal*64)
                mixed[y^program.centers] += p*bit/(normal*64)
            # Independently tilt the original hot named word, then discard its frame.
            full = [w**error_count(records,y)*((1-x)*int(((g^y)&program.pinned)==0)
                    +x*int(((g^y)&program.pinned)==program.centers)) for y in range(64)]
            scale = sum(full)
            for y,p in enumerate(full):
                direct[y] += p/(64*scale)
            tests += len(full)
        assert direct==mixed and sum(direct)==1
        for b in range(1,len(program.changed)+1):
            diff = sum(p-q for y,(p,q) in enumerate(zip(base,mixed)) if program.imbalance(y)>=b)
            receipt = sum(posterior(program.sector_odds(g,w),x)-posterior(1/program.sector_odds(g,w),x)
                          for g in range(64) if program.imbalance(g)>=b)/64
            assert diff==receipt
            events += 1
    return tests,events


def binomial_prices():
    checks = tails = 0
    for j,w in product((1,2,3,8,17,32,64,96,127,160),(F(1,2),F(1,4),grid_weight(COLD_CELL))):
        counts = {2*i-j:comb(j,i) for i in range(j+1)}
        assert sum(c*s*s for s,c in counts.items())==j*(1<<j)
        assert sum(c*s**4 for s,c in counts.items())==(3*j*j-2*j)*(1<<j)
        mean = ((w+1/w)/2)**j
        exact_floor = sum(c*(w**(-s)-w**s) for s,c in counts.items() if s>0)/(1<<j)
        upper = sum(c*w**(-abs(s)) for s,c in counts.items())/(1<<j)
        assert mean-1 <= exact_floor <= mean <= upper <= 2*mean
        joint = sum(c*max(1,w**(-s)) for s,c in counts.items())/(1<<j)
        assert exact_floor <= joint <= mean+F(1,2)
        checks += len(counts)
        if j>=64:
            favorable = F(sum(c for s,c in counts.items() if s>0 and 4*s*s>=j),1<<j)
            assert favorable >= F(3,32)
            exponent = isqrt(j)//4
            x = w**exponent/(1+w**exponent)
            smallest = min(s for s in counts if s>0 and 4*s*s>=j)
            gap = posterior(w**(-smallest),x)-posterior(w**smallest,x)
            assert gap >= F(3,4) and favorable*gap-F(2,100) > F(1,20)
            outside = sum(c for s,c in counts.items() if s*s>100*j)
            assert 100*outside <= 1<<j
            tails += 1
    return checks,tails


def midpoint_prices():
    tests = caps = centers = 0
    for j in (1,2,8,17,32,127,160,512,1024,4096):
        for eps in (F(0),F(1,100),F(1,20),F(1,8),F(1,4)):
            b = binomial_imbalance_cap(j,eps)
            first = (j+b)//2+1
            tail = sum(comb(j,i) for i in range(first,j+1))
            assert tail <= 2*eps*(1<<j)
            if b:
                assert 2*eps*(1<<j) < tail+comb(j,(j+b)//2)
            if j in (1024,4096) and eps==F(1,100):
                assert 2*isqrt(j) <= b <= F(21,10)*isqrt(j)
            caps += 1
    for w,s,x in product((F(1,2),grid_weight(COLD_CELL)),range(1,18),(F(j,32) for j in range(33))):
        t = w**(-s)
        ppos,pneg = posterior(t,x),posterior(1/t,x)
        assert abs((1+x)/2-ppos) <= (1-x)/2 and abs(x/2-pneg) <= x/2
        u = x*(1-x)
        diff = (t-1/t)*u/(1+(t+1/t-2)*u)
        assert diff==ppos-pneg and 0<=diff<=(t-1)/(t+1)
        zero_copy_mid = F(1,2)+(t-1)/(4*(t+1))
        assert abs(zero_copy_mid-(1+diff)/2)<=(t-1)/(4*(t+1))
        centers += 1
        tests += 1
    return caps,tests,centers


def physical(decorated,rng):
    native,keep = socket_fixture(decorated,rng,copies=64)
    records = native.restriction(keep,flipped=1<<3)
    sites = len(native.sites)
    w = grid_weight(COLD_CELL)
    program = BufferedSitePrograms(records,sites,2)
    changed = [records[i] for i in program.changed]
    _,dependencies = fundamental([r for r,_ in changed])
    assert not dependencies
    free = [i for i in range(sites) if not program.pinned>>i&1]
    assert len(free)<=12 and len(records)==250 and len(changed)>=100
    full = (1<<len(changed))-1
    names = {abs(v) for row in native.printed for v in row}
    atom_tests = 0
    scores = []
    j = len(changed)
    for number in (0,j//2,j//2+1,j):
        wanted = sum(1<<i for i in rng.sample(range(j),number))
        frame = HardEquations([(r,h^(wanted>>i&1)) for i,(r,h) in enumerate(changed)],
                              sites,full).draw(rng)
        assert program.imbalance(frame)==2*number-j
        base = [frame&program.pinned | sum(((mask>>i)&1)<<site for i,site in enumerate(free))
                for mask in range(1<<len(free))]
        loss = [error_count(records,y) for y in base]
        shifted = [error_count(records,y^program.centers) for y in base]
        assert all(old-new==2*number-j for old,new in zip(loss,shifted))
        low,high = min(loss),max(loss)
        tickets = [w.numerator**(e-low)*w.denominator**(high-e) for e in loss]
        other_low,other_high = min(shifted),max(shifted)
        assert tickets==[w.numerator**(e-other_low)*w.denominator**(other_high-e) for e in shifted]
        assert w**(other_low-low)==program.sector_odds(frame,w)
        def reference(g,random):
            assert g==frame
            return base[weighted_choice(tickets,random)]
        y,calls = program.draw(frame,w,reference,lambda random: random.randrange(2),rng)
        assert calls>=1 and ((y^frame)&program.pinned) in (0,program.centers)
        price,word = native.complete(y)
        assert set(word)==names and price==literal_score(native.printed,word)
        yc,cc = program.draw(frame,w,reference,lambda random: random.randrange(2),rng,
                             imbalance_cap=isqrt(100*j))
        if (2*number-j)**2>100*j:
            assert cc in (0,1)
        else:
            assert cc>=1
        assert ((yc^frame)&program.pinned) in (0,program.centers)
        scores.append((number,price,calls,cc))
        atom_tests += len(base)*2
    return len(native.printed),sites,len(records),j,len(free),atom_tests,scores


if __name__=="__main__":
    print("Direct joint frame and named-word atoms, frame-discarded event identities",exact_marginals(),flush=True)
    print("Binomial copy comparisons and positive-tail tests",binomial_prices(),flush=True)
    print("Exact tail cutoffs and paired midpoint probabilities",midpoint_prices(),flush=True)
    for decorated in (False,True):
        print("Printed rows, named sites, retained, changed, free, fiber atoms, score and copy receipts",
              physical(decorated,Random(291770+decorated)),flush=True)
