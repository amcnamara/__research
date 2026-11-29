"""Exhaustive character, proper-clause, physical estimation and oracle controls."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from random import Random

from check_matching_energy_queries_on_sibling_restrictions import gap_control, sat, satisfies
from check_three_gibbs_levels_on_adjacent_sat_restrictions import (
    CORNERS, PERFECT, check_literal_block, weighted_min,
)
from three_estimates_for_the_registered_gibbs_mean import microscopic_sat_queries
from three_gibbs_levels_on_adjacent_sat_restrictions import ACCURACY, combine_gap_sources, energy_interval
from weak_numerical_lists_for_isolated_sat_measurements import (
    adaptive_estimates, blind_list, bounded_fair_estimate, budgeted_list, conditional_matrix, digits, dot,
    fourier_word, index, isolated_formula,
    prefix_disjunction, printed_record, residue_predicates, residue_print, scalar_measurement,
    threshold_formula, verified_by_prefix_lists, verified_from_weak_lists, weak_single_address,
)


def projection_controls():
    projections = inner = 0
    for k in (1,2,3,4):
        size = 3**k
        bank = [digits(j,k) for j in range(size)]
        for error in bank:
            turn = sum(2 if dot(a,error) == 0 else -1 for a in bank[1:])
            assert F(turn,2*(size-1)) == (1 if not any(error) else -F(1,size-1))
            projections += size-1
    rng = Random(67217)
    for n,k in ((1,1),(3,2),(7,5),(3,64)):
        for _ in range(50):
            t = tuple(rng.randrange(3) for _ in range(n))
            a = digits(rng.randrange(1,3**k),k)
            mat = conditional_matrix(t,a,rng)
            assert tuple(dot(a,column) for column in zip(*mat)) == t
            inner += 1
    # For every 2x2 matrix and multiplier, each fixed column target has exactly three preimages.
    bank = list(product(range(3),repeat=2))
    counts = Counter((a,(dot(a,x),dot(a,y))) for a in bank[1:] for x in bank for y in bank)
    assert all(v == 9 for v in counts.values()) and len(counts) == 72
    return projections,inner,len(counts)


def predicates():
    pins = lambda w:tuple((j if b else -j,) for j,b in enumerate(w,1))
    compared = isolated = singleton = 0
    old = ((1,-2,3),)
    for coeff,offset in product(product(range(3),repeat=3),range(3)):
        broad,narrow = residue_predicates(old,coeff,offset)
        assert all(len(row)==3 and len(set(map(abs,row)))==3 for row in broad+narrow)
        for word in product((0,1),repeat=3):
            truth = satisfies(old,word)
            code = (dot(coeff,word) + offset) % 3
            for rows,level in ((broad,1),(narrow,0)):
                assert sat(pins(word)+rows) == (truth and code<=level)
                compared += 1
        sat.cache_clear()
    for x,y in product(range(8),repeat=2):
        for rhs in product((0,1),repeat=2):
            native = isolated_formula(old,3,(x,y),rhs)
            count = 0
            for word in product((0,1),repeat=3):
                packed = sum(bit<<j for j,bit in enumerate(word))
                true = satisfies(old,word) and all((a&packed).bit_count()%2==b for a,b in zip((x,y),rhs))
                assert sat(pins(word)+native)==true
                count += int(true)
                isolated += 1
            singleton += int(count==1)
        sat.cache_clear()
    return compared,isolated,singleton


def prefix_controls():
    rng = Random(98563)
    pool = list(product((0,1),repeat=4))
    origin = ((1,2,3),(-1,-3,4))
    total = 0
    for size in range(17):
        chosen = rng.sample(pool,size)
        formula = prefix_disjunction(origin,4,chosen)
        for w in pool:
            pins = tuple((i if b else -i,) for i,b in enumerate(w,1))
            assert sat(pins + formula) == (satisfies(origin,w) and w in chosen)
            total += 1
        sat.cache_clear()
    codes = [digits(i,2) for i in range(9)]
    for mask in range(512):
        live = [c for i,c in enumerate(codes) if mask>>i&1]
        reply = tuple(2-int(any(v[i]<=1 for v in live))-int(any(v[i]==0 for v in live)) for i in range(2))
        if len(live)==1:
            assert reply == live[0]
    return total,512


class NativeBank:
    """A numerical test oracle on three known finite layouts, reading only literal clauses."""
    def __init__(self, decorated):
        self.decorated = decorated
        self.layouts = tuple(combine_gap_sources(b,c) for b,c in
                             ((PERFECT,PERFECT),(PERFECT,CORNERS),(CORNERS,CORNERS)))
        self.records = {w:printed_record(w,decorated) for w in self.layouts}
        self.values = tuple(sum(energy_interval(w,weighted_min(w.weighted),decorated),F(0))/2
                            for w in self.layouts)
        self.addresses = []
        signatures = [()]*3
        width = 25 if decorated else 19
        # Stop when the complete literal columns distinguish the three fixture prints.
        for gate in range(self.layouts[0].gates):
            pos = ((124*gate+120)*16+4)*width
            new = [s+(self.records[w][1](pos),) for s,w in zip(signatures,self.layouts)]
            if len(set(new)) > len(set(signatures)):
                self.addresses.append(pos)
                signatures = new
            if len(set(signatures))==3:
                break
        self.lookup = {s:i for i,s in enumerate(signatures)}
        assert len(self.lookup)==3

    def record(self, layout, decorated):
        assert decorated==self.decorated
        return self.records[layout]

    def actual(self, records):
        return tuple(self.lookup[tuple(read(j) for j in self.addresses)] for n,read in records)

    def exact(self, records):
        return (tuple(self.values[j] for j in self.actual(records)),)


def native_controls():
    rng = Random(92153)
    instances = endpoints = literal = scalar = passed = weak = 0
    witness = (0,1,1)
    unique = tuple(r for r in CORNERS if satisfies((r,),witness))
    assert sum(satisfies(unique,w) for w in product((0,1),repeat=3))==1
    for decorated in (False,True):
        bank = NativeBank(decorated)
        rows = tuple(sorted(set(bank.addresses)))
        for j,layout in enumerate(bank.layouts):
            printer = layout.printing(decorated)
            for addr in rows:
                literal += check_literal_block(printer,addr//printer.block_size)
            lo,hi = energy_interval(layout,weighted_min(layout.weighted),decorated)
            assert all(layout.symbol(v,decorated)==j for v in (lo-ACCURACY,hi+ACCURACY))
            endpoints += 2
        @cache
        def make(coeff,offset):
            return residue_print(unique,coeff,offset,gap_control)
        for coeff in product(range(3),repeat=3):
            for b in range(3):
                r = bank.record(make(coeff,b),decorated)
                assert bank.actual((r,))[0] == (dot(coeff,witness)+b)%3
                instances += 1
        def measured(t):
            return scalar_measurement(t,2,1,make,bank.exact,decorated,rng,bank.record)
        for t in product(range(3),repeat=3):
            for _ in range(4):
                assert measured(t)==dot(t,witness)
                scalar += 1
        # On each actual one-print query the next band is the most likely reported value.
        h = {}
        for t in product(range(3),repeat=3):
            counts = Counter()
            for a,b in product((1,2),range(3)):
                layout = make(tuple(a*z%3 for z in t),b)
                truth = bank.actual((bank.record(layout,decorated),))[0]
                for wrong,weight in ((0,9),(1,16)):
                    bit = layout.symbol(bank.values[(truth+wrong)%3],decorated)
                    counts[(a*(bit-b))%3] += weight
                    weak += 1
            h[t] = counts
        for name in product(range(3),repeat=3):
            counts = [sum(h[t][(dot(t,name)+j)%3] for t in h) for j in range(3)]
            mass = F(sum(x*x for x in counts)-sum(x*y for x,y in combinations(counts,2)),sum(counts)**2)
            assert mass == (F(1,625) if name==witness else 0)
        assert fourier_word(3,measured,F(1),lambda w:satisfies(unique,w),rng)==witness
        if not decorated:
            seed = next(s for s in range(64) if first_hash_keeps(witness,s))
            actual = verified_from_weak_lists(unique,3,1,1,F(2,3),gap_control,bank.exact,decorated,
                                              Random(seed),attempts=1,record=bank.record)
            assert actual == witness
        for mask in (1,31,63,98,127,165,221,254,255):
            old = tuple(r for i,r in enumerate(CORNERS) if mask>>i&1)
            # Two plausible reports, where either order is allowed.
            def pair(records):
                truth = bank.actual(records)
                fake = tuple((j+1)%3 for j in truth)
                outputs = [tuple(bank.values[j] for j in t) for t in (truth,fake)]
                rng.shuffle(outputs)
                return outputs
            word = verified_by_prefix_lists(old,3,1,gap_control,pair,decorated,record=bank.record)
            assert (word is not None) == sat(old)
            if word is not None:
                assert satisfies(old,word)
                passed += 1
        make.cache_clear()
        sat.cache_clear()
    return instances,endpoints,literal,scalar,passed,weak


def first_hash_keeps(word, seed):
    rng = Random(seed)
    length = rng.randrange(1,len(word)+2)
    masks = [rng.getrandbits(len(word)) for _ in range(length)]
    rhs = [rng.randrange(2) for _ in masks]
    packed = sum(b<<j for j,b in enumerate(word))
    return all((a&packed).bit_count()%2==b for a,b in zip(masks,rhs))


def spectral_checks():
    # Three-valued observation law given t. Fractional prefix mass uses only rational cosines.
    rng = Random(67621)
    words = list(product(range(3),repeat=3))
    w = (1,0,1)
    law = {}
    for t in words:
        true = dot(t,w)
        row = [F(0)]*3
        if rng.randrange(2):
            row[true],row[(true+1)%3] = F(9,25),F(16,25)
        else:
            row[true],row[(true+2)%3] = F(9,25),F(16,25)
        law[t] = row
    def weights(freq):
        vals = [sum((law[t][(dot(t,freq)+j)%3] for t in words),F(0))/len(words) for j in range(3)]
        return vals, sum(x*x for x in vals) - sum(a*b for a,b in combinations(vals,2))
    powers = {v:weights(v)[1] for v in words}
    real = (3*weights(w)[0][0]-1)/2
    assert real==F(1,25) and powers[w]>=real**2
    checked = 0
    for j in range(4):
        for u in product(range(3),repeat=j):
            total = F(0)
            for tail in product(range(3),repeat=3-j):
                obs = [F(0)]*3
                for x in product(range(3),repeat=j):
                    for b,p in enumerate(law[x+tail]):
                        obs[(b-dot(x,u))%3] += p/(3**j)
                total += (sum(a*a for a in obs)-sum(a*b for a,b in combinations(obs,2)))/(3**(3-j))
            assert total == sum(p for s,p in powers.items() if s[:j]==u)
            checked += 1
    # Distinct nonzero linear displacements can hide the correct word from a plurality rule.
    assert F(16,25)>F(9,25)>F(1,3)
    for size in (3,9,27):
        for length in range(1,min(5,size)):
            p=F(length,size)+F(1,100)
            corr=(size*p/length-1)/(size-1)
            assert corr >= F(1,100*length)
    return checked,real,powers[w]


def decision_costs():
    ask = ((1,),)
    no = ((1,),(-1,))
    tests = searches = 0
    for k in (1,2,3):
        size = 3**k
        menus = [tuple((i,j) for j in range(3)) for i in range(k)]
        for truth in range(size):
            d = digits(truth,k)
            questions = [(ask if bit==2 else no, ask if bit else no) for bit in d]
            for bound in range(-1,size+1):
                assert sat(threshold_formula(questions,bound)) == (truth>=bound)
                tests += 1
            for selected in (None,sorted({0,truth,size-1})):
                calls = 0
                def decide(query):
                    nonlocal calls
                    calls += 1
                    return sat(query)
                result = adaptive_estimates(menus,questions,decide,selected)
                cap = size if selected is None else len(selected)
                assert calls <= (cap-1).bit_length()
                assert result == tuple(m[2-i] for m,i in zip(menus,d))
                searches += 1
        sat.cache_clear()
    for lo,hi in ((0,0),(0,1),(1,2)):
        rows = CORNERS
        qs = microscopic_sat_queries(rows,(lo,hi))
        for b in range(4):
            assert sat(threshold_formula((qs,),b)) == (int(lo>=1)+int(hi>=1)>=b)
            tests += 1
        for seed in range(24):
            assert bounded_fair_estimate(((0,1,2),),(qs,),Random(seed))[0] in (0,1,2)
    rng = Random(1)
    for k in (1,3,64):
        menus = [tuple(range(3))]*k
        out = blind_list(menus,min(3**k,5),rng)
        assert len(set(out))==len(out) and all(len(v)==k for v in out)
    class Start:
        def __init__(self,j):
            self.j=j
        def randrange(self,n):
            return self.j
    counts = 0
    k = 2
    menus = ((0,1,2),)*k
    for truth,budget,limit in product(range(9),range(4),range(1,5)):
        d = digits(truth,k)
        questions = [(ask if bit==2 else no, ask if bit else no) for bit in d]
        correct = 0
        for start in range(9):
            calls = []
            def decide(q):
                calls.append(1)
                return sat(q)
            out = budgeted_list(menus,questions,decide,budget,limit,Start(start))
            assert len(calls)<=budget and len(out)<=limit
            correct += tuple(2-x for x in d) in out
            counts += 1
        assert correct == min(9,limit*2**budget)
    # This menu has exponentially many addresses and large bins addressed without materializing them.
    k=65
    menus=((0,1,2),)*k
    many=[(no,no)]*k
    assert (2,)*k in budgeted_list(menus,many,lambda q:False,104,2,rng)
    return tests,searches,counts


def fair_bits():
    class Fixed:
        def __init__(self, first, second):
            self.values = iter((first,second))
        def getrandbits(self, bits):
            return next(self.values)
    tests = 0
    least = F(1)
    for size in (3,5,9):
        for w in range(4):
            denom = 1 << (w+(4*size-1).bit_length()+3)
            for truth in range(size):
                counts = Counter(weak_single_address(size,w,lambda j,z:j<=truth and z==0,Fixed(u,v))
                                 for u in range(denom) for v in range(1<<w))
                actual = F(counts[truth],denom*(1<<w))
                assert actual >= F(1,size)+F(3,denom)
                least = min(least,actual-F(1,size))
                tests += denom*(1<<w)
    return tests,least


if __name__ == "__main__":
    print("Nonzero characters, conditioned matrices, exact uniform fibers",projection_controls())
    print("Literal mod-three and isolation projections, singleton fibers",predicates())
    print("Proper prefix choices and joint truth tables",prefix_controls())
    print("Physical queries, endpoints, literal rows, scalar hashes, pruning words and weak native phases",native_controls())
    print("Exact noisy prefix powers, real signal and coherent recovery probability",spectral_checks())
    print("Actual SAT thresholds and adaptive searches",decision_costs())
    print("Bounded fair-bit tapes and positive smallest finite advantage",fair_bits())
