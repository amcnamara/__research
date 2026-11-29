"""Pivot pin probabilities and unary concentration in an augmented signed source."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, islice, product
from math import ceil, prod
from random import Random

from affine_product_side_search import solve_rows
from check_boolean_gates_in_four_lift_matchings import literal_system
from check_flat_literal_corners_on_matching_gates import subspace_words
from flat_literal_corners_on_matching_gates import FlatMatchingCircuitLift, flat_guarded_cnf
from native_collision_penalties import rows_pinning_supplied_list
from parity_scores_at_five_row_junctions import COLD, thermal_table


def row_basis(rows):
    basis = {}
    for mask in rows:
        while mask:
            index = mask.bit_length() - 1
            if index not in basis:
                basis[index] = mask
                break
            mask ^= basis[index]
    return basis


def counts_on_words(rows, free, fixed):
    """Discard constant factors, returning literal truth histograms for every word."""
    free_mask = sum(1 << (v-1) for v in free)
    assert fixed & free_mask == 0
    allowed = [(sum(1 << (abs(x)-1) for x in row), sum(1 << (-x-1) for x in row if x < 0))
               for row in rows if any(v in free for v in map(abs, row))]
    result = {}
    for values in product(range(2), repeat=len(free)):
        word = fixed | sum(b << (v-1) for v, b in zip(free, values))
        hist = [0]*4
        for mask, signs in allowed:
            hist[((word & mask) ^ signs).bit_count()] += 1
        result[values] = (word, hist)
    return result


def conditional_test(rows, pivots, ordinary, hidden, fixed, equations, t, decorated):
    """Test each revealed probability summing all hidden sites and all future pivots."""
    data = counts_on_words(rows, (*pivots, *ordinary, *hidden), fixed)
    base = [min(hist[j] for _, hist in data.values()) for j in range(4)]
    hs = thermal_table(decorated, t)
    h = [int(value * max(z.denominator for z in hs)) for value in hs]
    odds = max(hs)/min(hs)
    weights = Counter()
    accepted = set()
    mass_cache = {}
    rank = len(pivots)
    for vals, (word, hist) in data.items():
        key = tuple(x-b for x, b in zip(hist, base))
        if key not in mass_cache:
            mass_cache[key] = prod(w**c for w,c in zip(h,key))
        pair = (vals[rank:rank+len(ordinary)], vals[:rank])
        weights[pair] += mass_cache[key]
        if all((mask & word).bit_count() % 2 == bit for mask, bit in equations):
            accepted.add(pair)
    deg = [sum(v in map(abs,row) for row in rows) for v in pivots]
    assert sum(deg) <= 3*len(rows)
    factor = [odds**d for d in deg]
    bound = prod(r/(1+r) for r in factor)
    conditional_count = 0
    survived = 0
    for nonpivot in product(range(2), repeat=len(ordinary)):
        candidates = {bits: mass for (rest,bits), mass in weights.items() if rest == nonpivot}
        complete = [bits for b,bits in accepted if b == nonpivot]
        assert len(complete) == 1
        survived += candidates[complete[0]]
        for i in range(rank):
            for prefix in product(range(2), repeat=i):
                both = [sum(w for bits,w in candidates.items() if bits[:i+1] == (*prefix,bit))
                        for bit in (0,1)]
                assert max(both)*factor[i].denominator <= min(both)*factor[i].numerator
                conditional_count += 2
        assert candidates[complete[0]]*bound.denominator <= sum(candidates.values())*bound.numerator
    assert survived*bound.denominator <= sum(weights.values())*bound.numerator
    # Certify the Jensen comparison without any fractional powers: enumerate
    # each elementary symmetric sum and apply AM-GM through integer R-th powers.
    inv_odds = [1/x for x in factor]
    # The homogeneous rounded mean gives a rational upper bound even if R
    # does not divide the degree sum. The per-prefix checks still use true d_i.
    for j in range(1,rank+1):
        terms = [prod(block) for block in combinations(inv_odds,j)]
        arithmetic = sum(terms)/len(terms)
        assert arithmetic**rank >= prod(inv_odds)**j
    assert bound <= (1+odds**(-ceil(F(sum(deg),rank))))**(-rank)
    return len(data), conditional_count, tuple(deg)


def small_augmented():
    rows = [(1,2,-3),(-2,3,4),(1,-3,5),(4,5,6),(-4,6,-7),
            (2,-6,7),(-2,-5,7),(-1,6,7)]
    # Mixed original/fresh incidences and a deliberately lopsided repeated field.
    rows.extend([(1,-6,7)]*11)
    eq = ((0b01001,1),(0b10010,0),(0b11100,1))
    seen = Counter()
    for t,dec in product((F(1,2), COLD), (False,True)):
        for pivots in ((1,2,3),(3,1,2)):
            words, conditionals, ds = conditional_test(rows,pivots,(4,5),(6,7),0,eq,t,dec)
            assert max(ds) >= 3*min(ds)
            seen['summed_signed_words'] += words
            seen['two_sided_prefix_bounds'] += conditionals
    return dict(seen)


def flat_rank_and_pins():
    result = []
    for gates in (((1,2,3,0),), ((1,2,3,0),(1,3,4,1)), ((1,1,2,1),(2,2,3,1),(1,3,4,0))):
        lift = FlatMatchingCircuitLift(gates)
        rows = tuple(lift.signed_rows())
        clean = [row for i,row in enumerate(rows) if i//4 not in lift.crossings]
        equations = literal_system(clean)
        assert all(b == 0 for _,b in equations)
        basis = row_basis(mask for mask,_ in equations)
        assert len(basis) == 306*len(gates)
        assert 2*lift.fibers-len(basis) == 6*len(gates)+2*len(lift.occurrences)
        result.append((len(rows),len(basis)))
        if len(gates) != 1:
            continue
        pivot_ids = sorted(j+1 for j in basis)
        pivots = tuple(pivot_ids[j] for j in (10,91,240))
        h, k = 2*lift.fibers+1, 2*lift.fibers+2
        extra = [(-pivots[0],h,-k)]*13 + [(pivots[1],-h,k),(pivots[1],pivots[2],k)]
        augmented = list(rows)+extra
        origin = lift.raw_witness({0:0,1:1,2:0,3:0})
        fixed = origin & ~sum(1 << (v-1) for v in pivots)
        for dec in (False,True):
            words, tested, ds = conditional_test(augmented,pivots,(),(h,k),fixed,equations,COLD,dec)
            assert (words,tested) == (32,14) and len(set(ds)) >= 2
    return result


def eval_integer_polynomial(hist, p, q, degree):
    # Both polynomials use the common scale q**degree, which cancels in ratios.
    return sum(count * p**k * q**(degree-k) for k,count in hist.items())


def unary_tilt():
    lift = FlatMatchingCircuitLift([(1,2,3,0)])
    rows = tuple(lift.signed_rows())
    n = 2*lift.fibers
    rng = Random(80713)
    gauge = rng.getrandbits(n)
    signed = tuple(tuple(-v if gauge & (1 << (abs(v)-1)) else v for v in row) for row in rows)
    system = literal_system(signed)
    baseline = lift.raw_witness({0:0,1:0,2:0,3:0}) ^ gauge
    shores = [set() for _ in range(3)]
    for module in lift.modules:
        for i, shore in enumerate(module):
            for fiber in shore:
                shores[i].update((2*fiber,2*fiber+1))
    assert sum(map(len,shores)) == len(set.union(*shores)) == n
    mask = sum(1 << j for shore in sorted(shores,key=len,reverse=True)[:2] for j in shore)
    assert mask.bit_count()*3 >= 2*n
    assert all((mask & row).bit_count() == 2 for row,_ in system)
    distance = Counter()
    for x,y in product(range(2),repeat=2):
        errors = set(lift.matching({0:0,1:x,2:y,3:x&y}))
        points = set(subspace_words(solve_rows([(a,b^(i in errors)) for i,(a,b) in enumerate(system)],n)))
        assert {p ^ mask for p in points} == points
        for p in points:
            old_d,new_d = (p^baseline).bit_count(), (p^mask^baseline).bit_count()
            assert 3*max(old_d,new_d) >= n
            distance[old_d] += 1
    assert distance[0] == 1 and sum(distance.values()) == 1024
    far = {k:v for k,v in distance.items() if 3*k >= n}
    count, bad = sum(distance.values()), sum(far.values())
    assert bad == 977 and 2*bad >= count
    results = []
    for dec in (False,True):
        hs = thermal_table(dec,COLD)
        d = hs[0]*hs[1]/(hs[2]*hs[3])
        K = max(hs)/min(hs)
        # Print the entire four-sign orbit explicitly with either reference bit.
        for target,h,k in product(range(2),repeat=3):
            for x in range(2):
                signed_rows = [(1 if target else -1, a*2, b*3) for a,b in product((-1,1),repeat=2)]
                local = {1:x,2:h,3:k}
                truth_counts = [sum(local[abs(v)] ^ (v < 0) for v in row) for row in signed_rows]
                weight = prod(hs[j] for j in truth_counts)
                good = hs[1]*hs[2]**2*hs[3]
                assert weight == good * (d if x != target else 1)
        # At the native t and one repeat evaluate the actual conditional far mass.
        # The base histogram is identical on all valid fibers, as checked on
        # literal gates in check_flat_literal_corners_on_matching_gates.py.
        max_d = max(distance)
        total = eval_integer_polynomial(distance,d.numerator,d.denominator,max_d)
        tail = eval_integer_polynomial(far,d.numerator,d.denominator,max_d)
        assert tail > 0 and total >= tail
        # Q(far) <= 2^n d^(n/3). Cube so this comparison stays integral.
        assert tail**3 * d.denominator**n <= (total << n)**3 * d.numerator**n
        # Compare the event-based lower bound C >= U(far)^2/Q(far)
        # directly with the proposed dyadic bound, without cube roots.
        assert (bad**2*total << (n+2))**3 * d.numerator**n >= (count**2*tail)**3 * d.denominator**n
        degree = max(Counter(abs(v) for row in rows for v in row).values())
        assert degree <= 32
        assert n*K**degree*d**40 < F(1, 1 << 1000)
        floor = tail.bit_length()-total.bit_length()
        floor -= (tail << -floor) < total if floor < 0 else tail < (total << floor)
        results.append((dec,floor))
    return n, count, bad, mask.bit_count(), results


def supplied_list_control():
    rng = Random(30541)
    coverage = Counter()
    # The empty guarded clause has only its known inactive matching.
    guarded, _, evaluate = flat_guarded_cnf([()],0,0)
    cases = ((FlatMatchingCircuitLift([(1,2,3,0)]), {0:0,1:1,2:1,3:1}),
             (FlatMatchingCircuitLift([(1,2,3,0),(1,3,4,1)]), {0:0,1:1,2:1,3:1,4:0}),
             (guarded, evaluate(0)))
    assert guarded.values_ok(evaluate(0)) and not guarded.values_ok(evaluate(1))
    for lift, values in cases:
        base = tuple(lift.signed_rows())
        s = len(base)
        n = 2*lift.fibers
        baseline = lift.raw_witness(values)
        system = literal_system(base)
        masks = [(a, sum(1 << (-v-1) for v in row if v < 0)) for (a,_),row in zip(system,base)]
        def hist(word, group):
            tab = [0]*4
            for i in group:
                mask, signs = masks[i]
                tab[((word & mask) ^ signs).bit_count()] += 1
            return tab
        clean = []
        macros = []
        for first in lift.first_group:
            start = 4*(first-6*72)
            clean.extend(range(start+288*i,start+288*(i+1)) for i in range(6))
            for j in range(4):
                _, modules = lift.crossings[first+j]
                indices = [4*(first+4*clone+j)+address for clone in range(4) for address in range(4)]
                macros.append((modules,indices))
        assert sum(map(len,clean)) + sum(len(g) for _,g in macros) == s
        good = hist(baseline,range(s))
        clean_hist = [hist(baseline,group) for group in clean]
        macro_hist = [hist(baseline,group) for _,group in macros]
        candidates = [baseline, lift.raw_witness(values,common=1), lift.public_word, rng.getrandbits(n)]
        for d in (1,2,5,15):
            candidates.append(baseline ^ sum(1 << i for i in rng.sample(range(n),d)))
        if values.get(1) == 1 and lift is not guarded:
            other = {k:0 for k in values}
            for x,y,z,c in lift.gates:
                other[z] = c ^ (other[x] & other[y])
            candidates.append(lift.raw_witness(other))
        for word in candidates:
            delta = word ^ baseline
            changed = {i for i,(a,_) in enumerate(system) if (a&delta).bit_count()%2}
            dirty = {i for i,g in enumerate(clean) if changed.intersection(g)}
            near = {i for i,(modules,_) in enumerate(macros) if dirty.intersection(modules)}
            extra = {i for i,(_,g) in enumerate(macros) if i not in near and changed.intersection(g)}
            assert len(dirty) <= len(changed) and len(near) <= 2*len(dirty) and len(extra) <= len(changed)
            # Outside these sets the full four-H histogram agrees, even when
            # many or all of the physical raw coordinates changed.
            for i,group in enumerate(clean):
                if i not in dirty:
                    assert hist(word,group) == clean_hist[i]
                    coverage['unchanged_clean_blocks'] += 1
            for i,(_,group) in enumerate(macros):
                if i not in near|extra:
                    assert hist(word,group) == macro_hist[i]
                    coverage['unchanged_crossing_macros'] += 1
            difference = sum(max(0,a-b) for a,b in zip(hist(word,range(s)),good))
            assert difference <= 288*len(dirty)+16*(len(near)+len(extra)) <= 336*len(changed)
            coverage['changed_syndromes'] += bool(changed)
            coverage['pure_crossing_changes'] += bool(extra and not dirty)
        # Stream the real generator without retaining its millions of repeated rows.
        precision = 7
        repeat = 350 + s.bit_length() + precision
        stream = rows_pinning_supplied_list(lift,baseline,precision)
        assert tuple(islice(stream,s)) == base
        orbit_profiles = set()
        for row, (a,_) in zip(base,system):
            literal = tuple(map(abs,row))
            wanted = (baseline & a).bit_count()%2
            orbit = tuple(islice(stream,4))
            expect = {tuple(-v if mask & (1 << j) else v for j,v in enumerate(literal))
                      for mask in range(8) if mask.bit_count()%2 != wanted}
            assert set(orbit) == expect
            assert tuple(islice(stream,4*(repeat-1))) == orbit*(repeat-1)
            orbit_profiles.add((wanted, tuple(tuple(int(v<0) for v in r) for r in orbit)))
        assert next(stream,None) is None
        coverage['verified_appended_rows'] += 4*repeat*s
        for decorated in (False,True):
            hs = thermal_table(decorated,COLD)
            even, odd = hs[0]*hs[2]**3, hs[1]**3*hs[3]
            for wanted, signs in orbit_profiles:
                for bits in product(range(2),repeat=3):
                    spectrum = [sum(b ^ sign for b,sign in zip(bits,r)) for r in signs]
                    weight = prod(hs[j] for j in spectrum)
                    assert weight == (odd if sum(bits)%2 == wanted else even)
                    coverage['literal_orbit_weights'] += 1
            assert max(hs)/min(hs) < 2**260 and even/odd < F(1,2**252)
            assert 336*260-252*repeat <= -precision-s.bit_length()
        try:
            next(rows_pinning_supplied_list(lift,lift.public_word,precision))
        except ValueError:
            coverage['rejected_nonmatchings'] += 1
        else:
            raise AssertionError('an overlapping supplied list was accepted')
    assert coverage['pure_crossing_changes'] >= 2
    return dict(coverage)


if __name__ == '__main__':
    print('Conditional pivot odds after marginalizing new signed sites', small_augmented(), flush=True)
    print('Flat signed row counts and clean parity ranks', flat_rank_and_pins(), flush=True)
    print('Exact conditional unary-tilted far mass, log2 floors on both printers', unary_tilt(), flush=True)
    print('Literal penalty-orbit publication and known-coset comparison', supplied_list_control(), flush=True)
