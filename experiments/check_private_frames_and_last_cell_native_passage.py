"""Test fixed-frame normalization, cold optima and named passage on the two received printers."""

from fractions import Fraction as F
from itertools import product
from math import comb, lcm, log, prod
from random import Random

from canceling_unobserved_star_components_in_activity_polynomials import fundamental
from centering_the_odds_of_one_pinned_signed_sat_row import calibrated_profile
from check_genuine_hot_sat_rows_and_one_cold_temperature import ln
from check_normalized_sat_temperature_after_one_or_two_qubits import cell_energy, expectation, program_vector, square_effects
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from cold_parity_prefixes_on_hidden_signed_ladders import weighted_choice
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL, HardEquations
from included_rows_at_one_common_sat_temperature import grid_weight
from native_words_at_the_last_sat_temperature_after_a_private_message import LastCellNativeWords
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from shortened_currents_and_sampled_star_equations import near_square_sample
from synthesizing_pauli_clause_updates import parity
from transporting_one_pinned_sector_of_the_retained_sat_law import image


def orthogonal_partner(state):
    out = []
    for a, b in zip(state[::2], state[1::2], strict=True):
        out.extend((-b, a))
    return tuple(out)


def quantum_frames(qubits):
    n = 1 << (2*qubits)
    dim = 1 << qubits
    effects = square_effects(qubits)
    tau = tuple(sum(e[i][i] for i in range(dim))/dim for e in effects)
    pure, minor, mixtures, pairs = {}, {}, [], []
    for g in range(n):
        state = program_vector(qubits, g)
        pair = state, orthogonal_partner(state)
        assert sum(x*y for x, y in zip(*pair)) == 0
        for v in pair:
            pure[v] = tuple(expectation(v, e) for e in effects)
            low = [max(0, p-ref/2) for p, ref in zip(pure[v], tau)]
            assert sum(low) >= F(1, 2)
            minor[v] = tuple(p/sum(low) for p in low)
            assert all(2*p >= q for p, q in zip(pure[v], minor[v]))
        prob = F(1+g%3, 4)
        mixtures.append(tuple(prob*x+(1-prob)*y for x,y in zip(pure[pair[0]],pure[pair[1]])))
        pairs.append((pair, prob))
    return dim, tau, minor, mixtures, pairs


def visible_deficit(law):
    return sum(float(p)*log(float(len(law)*p)) for p in law if p)


def event_tables(qubits):
    dim, tau, minor, hot, pairs = quantum_frames(qubits)
    n = len(tau)
    if n == 4:
        events = [tuple(y for y in range(n) if mask>>y & 1) for mask in range(1<<n)]
    else:
        events = [(y,) for y in range(n)] + [tuple(y for y in range(n) if y.bit_count() >= j)
                                              for j in range(5)]
    weights = (F(1), F(1,4), grid_weight(COLD_CELL), F(1,256)**2)
    atoms = denominators = comparisons = informative = 0
    for w in weights:
        W = [w**cell_energy(y, 2*qubits) for y in range(n)]
        Z = sum(W)/n
        pi = [value/sum(W) for value in W]
        joint, ratios = [], []
        for g, (pair, prob) in enumerate(pairs):
            j = [hot[g][y^g]*W[y]/Z for y in range(n)]
            joint.append(j)
            ratios.append(sum(j))
            assert all(0 <= p <= dim*q for p,q in zip(hot[g],tau))
            avg = prob*visible_deficit(minor[pair[0]])+(1-prob)*visible_deficit(minor[pair[1]])
            assert avg <= 2*(visible_deficit(hot[g])+log(2*dim))+1e-12
            for selected in (tuple(minor), pair, (pair[0],), (pair[1],)):
                mass = sum(p for v,p in zip(pair,(prob,1-prob)) if v in selected)
                floor = min(sum(minor[v][y^g]*W[y] for y in range(n))/Z for v in selected)
                assert ratios[-1] >= mass*floor/2
                if mass >= F(1,2):
                    assert ratios[-1] >= floor/4
                denominators += 1
            atoms += n
        for event in events:
            target = sum(pi[y] for y in event)
            numerators = [sum(j[y] for y in event) for j in joint]
            probabilities = [num/den for num,den in zip(numerators,ratios)]
            reference = sum(sum(tau[y^g]*W[y]/Z for y in event) for g in range(n))/n
            assert reference == target and sum(numerators)/n <= dim*target
            for floor in sorted(set(ratios))[::max(1,n//4)]:
                exceptional = F(sum(den < floor for den in ratios),n)
                bound = exceptional + dim*target/floor
                assert sum(probabilities)/n <= bound
                for z in (F(1,8),F(1,2)):
                    assert F(sum(p > z for p in probabilities),n) <= exceptional+dim*target/(z*floor)
                informative += 0 < bound < 1
                comparisons += 1
    assert informative > 0
    return atoms, denominators, comparisons, informative


def rare_program():
    n = 32
    energy = [y.bit_count() for y in range(n)]
    event = {y for y in range(n) if energy[y] >= 3}
    marks = {7,15,23,31}
    assert marks <= event
    w = grid_weight(COLD_CELL)
    Z = sum(w**l for l in energy)/n
    pi = sum(w**energy[y] for y in event)/(n*Z)
    true_probability = numerator_mean = F(0)
    pinned = 0
    for g in range(n):
        law = [F(int(x==0)) if g in marks else F(1,n) for x in range(n)]
        weighted = [p*w**energy[x^g] for x,p in enumerate(law)]
        num = sum(p for x,p in enumerate(weighted) if (x^g) in event)
        true_probability += num/sum(weighted)/n
        numerator_mean += num/(n*Z)
        # Send the sign of one designated gauge parity; all Gibbs atoms outside its fiber vanish.
        for b in (0,1):
            mass = [F(2,n)*w**energy[x^g] if parity(x&3)==(b^parity(g&3)) else 0 for x in range(n)]
            assert sum(p for x,p in enumerate(mass) if parity((x^g)&3)==b) == sum(mass) > 0
            assert sum(p==0 for p in mass)==n//2
            pinned += 1
    alpha = F(len(marks), n)
    assert true_probability == alpha+(1-alpha)*pi
    assert numerator_mean <= 2*pi and true_probability > 10000*numerator_mean
    return len(marks), float(true_probability), float(numerator_mean), pinned


def calibrated_reads():
    rows = (1,2,3,1,2)
    signs = (0,1,1,0,0)
    _,_,_,hot,_ = quantum_frames(1)
    rng = Random(91291)
    calls = runs = 0
    for g,jitter in product(range(4), (F(-9,250), F(0), F(9,250))):
        def reader(factors,address):
            nonlocal calls
            calls += 1
            masses = [hot[g][x]*prod(w**(parity(x&r)^b) for r,(b,w) in zip(rows,factors))
                      for x in range(4)]
            p = sum(m for x,m in enumerate(masses) if parity(x&rows[address])^factors[address][0])/sum(masses)
            return max(F(0), min(F(1),p+jitter))
        for _ in range(3):
            before = calls
            word,pins = calibrated_profile(rows,signs,2,g,reader,rng)
            assert 2 <= calls-before <= 38
            assert all((parity(word&rows[i])^signs[i])==bit for i,bit in pins.items())
            assert hot[g][word^g] > 0
            runs += 1
    return calls,runs


def budgets():
    m = 10**24
    u = F(1,100000)**2/(4*3840*36)
    assert 100/(u*m/4-7) < F(222,10**8)
    assert 2*512*9 < u*m-100 and (F(3,10**5)-F(1,10**5))*m > 100
    lp,up = ln(F(3,2))
    beta = ln(256)[1]
    assert F(9,10**6)+5*beta/10**6 < lp/10000
    assert lp/10000-F(9,10**6) > F(3,10**5)
    allowance = F(7,10**6)+ln(2)[1]/10**6+F(11,10**8)*beta
    assert allowance/(1-F(1,10**8))+beta/10**7 < F(9,10**6)
    assert 128*beta+F(1,256**128) < 710
    assert F(710,25000000) < F(3,10**5)
    assert F(265569,10**8) > F(2629,10**6)+F(1041,1000*10**5)+F(16,10**6)
    for q,tol,threshold in ((F(0),F(12,10000),F(15,10000)),(F(1,1025),F(7,10000),F(19,10000))):
        assert q+F(1,10**7)+F(1,10000)+F(3,10**6)+tol < threshold < F(285,10**5)-tol
    bank = [F(comb(15,j)*3**(15-j),4**15) for j in range(16)]
    expected = sum(sum(bank[j:])**2 for j in range(1,16))
    assert expected==F(405989817103029675,144115188075855872)>F(45,16)+F(46,10000)
    return float(expected),float(100/(u*m/4-7)), float((lp/10000-F(9,10**6))/beta)


def colder_controls():
    # Two independent names with several literal observations, one genuinely flipped.
    rows = [1]*15+[2]*17
    h = [1]+[0]*(len(rows)-1)
    clean = [sum(parity(x&r) for r in rows) for x in range(4)]
    observed = [sum(parity(x&r)^b for r,b in zip(rows,h)) for x in range(4)]
    w0 = grid_weight(COLD_CELL)
    s = F(3,2)
    z = sum(w0**(l-observed[0])*s**b for l,b in zip(observed,clean))
    assert z < 1+F(1,10**12)
    tests = 0
    for power in range(1,9):
        costs = [w0**(power*(l-observed[0])) for l in observed]
        for cap in range(1,33):
            assert sum(p for p,b in zip(costs,clean) if b>=cap)*s**cap <= z
            tests += 1
    # The clean failure itself may peak in the middle. The received upper tail is monotone.
    hot = (0,1,1<<30,1<<20)
    mid,upper = [],[]
    for w in (F(1,256),F(1,8192),F(1,1<<22)):
        mass = [p*w**((y^1).bit_count()) for y,p in enumerate(hot)]
        mid.append(mass[3]/sum(mass))
        upper.append((mass[2]+mass[3])/sum(mass))
    assert mid[0] < mid[1] > mid[2] and upper[0] >= upper[1] >= upper[2]
    return tests, tuple(map(float,mid))


def socket_fixture(decorated,rng,copies=32):
    first = tuple(v if v%2 else -v for v in range(1,61))
    other = first[11:]+first[:11]
    base = first,tuple(-v for v in first),other,tuple(-v for v in other)
    lifted = SocketLift(base,copies,64,rng=rng,by_sign=True)
    original = ordinary_rows(tuple(lifted.materialize()))
    printed,_ = transformed([r for block in print_native(original,decorated)[2] for r in block],rng)
    native = LastCellNativeWords(printed)
    n = len(native.sites)
    _,keep = near_square_sample(native.rows,n,rng)
    return native,keep


def physical(decorated,rng):
    native,keep = socket_fixture(decorated,rng)
    n = len(native.sites)
    printed = native.printed
    assert (len(native.rows),n,len(keep))==(128,120,125)
    all_names = {abs(v) for row in printed for v in row}
    clean = native.restriction(keep)
    raw = tuple(r for r,_ in clean)
    _,deps = fundamental(raw)
    register = raw[0],raw[1]
    assert len(set(register))==2 and all(r.bit_count()==60 for r in raw)
    attempts = reference_draws = 0
    def reference(records,sites,weight,random):
        nonlocal attempts,reference_draws
        assert sites==n and weight==grid_weight(COLD_CELL)
        rhs = sum(b<<j for j,(_,b) in enumerate(records))
        # The independent Bernoulli mistakes have law proportional to weight^loss.
        # Every feasible syndrome has exactly the same number of named preimages.
        for _ in range(100000):
            attempts += 1
            mistakes = sum((random.randrange(weight.denominator+weight.numerator)<weight.numerator)<<i
                           for i in range(len(raw)))
            syndrome = mistakes^rhs
            if all(parity(syndrome&dep)==0 for dep in deps):
                fiber = HardEquations([(r,(syndrome>>i)&1) for i,r in enumerate(raw)],n,(1<<len(raw))-1)
                y = fiber.draw(random)
                assert image(raw,y)==syndrome
                reference_draws += 1
                return y
        raise AssertionError("finite syndrome control exhausted its test budget")
    costs = []
    for damage in (0,1<<3,0,1<<7):
        frame = rng.getrandbits(n)
        state = program_vector(1,image(register,frame))
        probs = [(expectation(state,e)+F(1,4))/2 for e in square_effects(1)]
        denom = lcm(*(p.denominator for p in probs))
        nums = [int(p*denom) for p in probs]
        measurements = []
        def measure(random):
            value = weighted_choice(nums,random)
            measurements.append(value)
            return value
        y,loss,word,count = native.draw(keep,damage,frame,register,reference,measure,rng)
        assert len(measurements)==count and measurements[-1]==image(register,y^frame)
        assert set(word)==all_names and literal_score(printed,word)==loss
        costs.append((image(raw,y)^sum(b<<i for i,(_,b) in enumerate(clean))).bit_count())
        costs.append(loss)
    frozen = []
    for _ in range(6):
        g = rng.getrandbits(n)
        loss,word = native.complete(g)
        assert set(word)==all_names and literal_score(printed,word)==loss
        frozen.append(loss)
    return len(printed),len(keep),attempts,reference_draws,list(zip(costs[::2],costs[1::2])),frozen


if __name__ == "__main__":
    print("One- and two-qubit atoms, conditional floors, event means and nontrivial bounds",
          event_tables(1),event_tables(2),flush=True)
    print("Rare marked frames, normalized vs unnormalized failure, forced named controls",rare_program(),flush=True)
    print("Adaptive fixed-frame reads and full basis words",calibrated_reads(),flush=True)
    print("Exact hot native cost, finite frame fraction, received optimization allowance",budgets(),flush=True)
    print("All colder word tails, intermediate clean failure peak",colder_controls(),flush=True)
    for kind in (False,True):
        print("Native rows, retained, error proposals, reference calls, cold misses/scores, forced costs",
              physical(kind,Random(738015+kind)),flush=True)
