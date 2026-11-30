"""Exhaust finite field prediction menus and the full native guard tensors at fixed truth."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import xor
from random import Random

from adaptive_activity_reads_before_a_binary_matching_score import (
    all_true_chart, contract_site, forbidden_triples, isolated_native_score, minimum_reads,
    separated_prediction,
)
from binary_matching_signatures_of_cubic_sat_witnesses import MatchingChart, first_mismatch, signed_two_word_prism
from check_binary_matching_signatures_of_cubic_sat_witnesses import change_port
from check_characteristic_two_helper_weights_for_native_exact_one import printed_profiles
from check_matched_ring_probes_for_planar_sat_witnesses import native_words
from check_sat_loss_at_five_row_junctions import print_native
from parsimonious_tubes_for_planar_cubic_sat import ClauseTubes, force_zero_fixture, loss
from witness_probe_isolation import BinaryField
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def points(field):
    return tuple((1,i) for i in range(field.size))+((0,1),)


def trits(field,table,chosen,indices):
    for v,j in reversed(tuple(zip(chosen,indices))):
        table = contract_site(field,table,v,points(field)[j])
    return table


@lru_cache(None)
def adaptive_depth(bits,table):
    field = BinaryField(bits)
    if not forbidden_triples(field,table):
        return 0
    return 1+min(max(adaptive_depth(bits,contract_site(field,table,i,p)) for p in points(field))
                 for i in range(len(table).bit_length()-1))


def symbolic_controls():
    cnt = Counter()
    rng = Random(32095)
    for bits in (1,2):
        field = BinaryField(bits)
        for n in (3,4,5):
            for _ in range(16):
                table = tuple(rng.randrange(field.size) for _ in range(1 << n))
                bad = forbidden_triples(field,table)
                assert bool(bad) == (first_mismatch(field,table) is not None)
                for k in range(n-2):
                    for chosen in combinations(range(n),k):
                        obstruction = any(not set(chosen).intersection(t) for t in bad)
                        actual = False
                        for indices in product(range(field.size+1),repeat=k):
                            reduced = trits(field,table,chosen,indices)
                            actual |= first_mismatch(field,reduced) is not None
                            cnt["specified projective restrictions"] += 1
                        assert actual == obstruction
    t = tuple((0x595fd6ff >> j) & 1 for j in range(32))
    assert len(minimum_reads(forbidden_triples(BinaryField(1),t))) == 3
    assert [adaptive_depth(b,t) for b in (1,2,3)] == [2,3,3]
    cnt["strict adaptive field comparisons"] += 3
    return cnt


@lru_cache(None)
def binary_predictions(n):
    f = BinaryField(1)
    coordinates = list(product(range(3),repeat=n))
    terms = []
    for w in range(1 << n):
        term = sum(1 << j for j,z in enumerate(coordinates)
                   if all(points(f)[p][(w >> i) & 1] for i,p in enumerate(z)))
        terms.append(term)
    near = [i for i in range(1,1 << n) if i.bit_count() <= 2]
    scores = {0}
    for mask in range(1 << len(near)):
        values = {i:(mask >> j) & 1 for j,i in enumerate(near)}
        values[0] = 1
        chart = MatchingChart(f,n,0,values.__getitem__)
        atoms = [x for x in range(1 << n) if chart.amplitude(x)]
        for a in range(1 << n):
            scores.add(reduce(xor,(terms[x ^ a] for x in atoms),0))
    return tuple(terms),tuple(scores)


@lru_cache(None)
def best_errors(table,budget):
    n = len(table).bit_length()-1
    terms,menu = binary_predictions(n)
    target = reduce(xor,(term for term,v in zip(terms,table) if v),0)
    best = min((m ^ target).bit_count() for m in menu)
    if budget and best:
        field = BinaryField(1)
        for j in range(n):
            cost = sum(best_errors(contract_site(field,table,j,p),budget-1) for p in points(field))
            best = min(best,cost)
    return best


def prediction_controls():
    cnt = Counter()
    for n in range(1,5):
        for w,z in combinations(range(1 << n),2):
            table = tuple(int(x in (w,z)) for x in range(1 << n))
            for budget in range(n+1):
                value = 1-F(best_errors(table,budget),3**n)
                assert value == separated_prediction(2,n,(w ^ z).bit_count(),budget)
                cnt["exact adaptive menu optima"] += 1
        cnt["different matching evaluators"] += len(binary_predictions(n)[1])
    for bits in (1,2):
        field = BinaryField(bits)
        w,z = 17,34
        changed = [i for i in range(6) if ((w ^ z) >> i) & 1]
        for budget in (0,1,2):
            hits = 0
            for coordinates in product(points(field),repeat=6):
                products = []
                partials = []
                for word in (w,z):
                    val = part = 1
                    for i,pair in enumerate(coordinates):
                        val = field.multiply(val,pair[(word >> i) & 1])
                        if i in changed[:budget]:
                            part = field.multiply(part,pair[(word >> i) & 1])
                    products.append(val)
                    partials.append(part)
                target = products[0] ^ products[1]
                prediction = target if budget == 2 or 0 in partials else products[0]
                hits += target == prediction
                cnt["literal two-word projective scores"] += 1
            assert F(hits,(field.size+1)**6) == separated_prediction(field.size,6,4,budget)
    for length in (3,4,11,128):
        padded = ClauseTubes(signed_two_word_prism(),length)
        m = len(padded.rows)
        d = 4*(1+3*length)
        for q in (2,4,64,256,1024):
            values = [separated_prediction(q,m,d,i) for i in range(d-1)]
            assert values == sorted(values) and values[-1] == 1 and values[-2] < 1
            cnt["growing exact projective budgets"] += len(values)
        if length in (3,4):
            assert (separated_prediction(64,m,d,0) >= F(2,3)) == (length == 4)
    return cnt


def check_all_true_coordinates(decorated, anchor, literal):
    """Transform the abstract chart and compare every actual private bit assignment."""
    field = BinaryField(1)
    stride = 3 + int(decorated)
    copies = 2 + int(decorated)
    chart = all_true_chart(decorated)
    addresses = [0, 1]  # First path vertex, first right guard.
    if decorated:
        addresses.append(3)
    addresses.extend((stride, 2*stride + 1))  # Second vertex, third right guard.
    if decorated:
        addresses.append(2*stride + 3)
    addresses.append(stride + 1)  # Middle right guard for the A xor B column.
    if decorated:
        addresses.append(stride + 3)
    for site, stationary in ((1, anchor), (copies + 1, 1 - anchor), (2*copies, 0)):
        guard = (tuple(int(bit == stationary) for bit in (0, 1)), (1, 1))
        chart = change_port(field, chart, site, guard)
    if decorated:
        for site, endpoint in ((2, anchor), (copies + 2, 1 - anchor)):
            decoration = tuple(tuple(int(bit != endpoint or value != endpoint)
                                     for bit in (0, 1)) for value in (0, 1))
            chart = change_port(field, chart, site, decoration)
    for word, truths in enumerate(literal):
        projected = sum(((word >> address) & 1) << j for j, address in enumerate(addresses))
        closing_jump = ((word >> (2*stride)) & 1) != anchor
        assert (truths >> 7) == closing_jump * chart[projected]
    return len(literal)


def native_budgets():
    cnt = Counter()
    field = BinaryField(1)
    for mode in (False,True):
        table = all_true_chart(mode)
        n = len(table).bit_length()-1
        bad = forbidden_triples(field,table)
        optimum = 5 if mode else 2
        assert len(bad) == (47 if mode else 6)
        assert len(minimum_reads(bad)) == adaptive_depth(1,table) == optimum
        # Binary witnesses for every underbudget fixed subset, on one common full frame.
        # points = ((1,0),(1,1),(0,1)).
        profile = (1,1,1,1,1,1,1,0) if mode else (0,)*5
        assert trits(field,table,range(n),profile) == (1,)
        for chosen in combinations(range(n),optimum-1):
            remaining = trits(field,table,chosen,[profile[j] for j in chosen])
            assert first_mismatch(field,remaining) is not None
            cnt["simultaneous underbudget restrictions"] += 1
        for anchor in (0,1):
            literal = printed_profiles(mode,anchor)
            cnt["literal all-true basis entries"] += check_all_true_coordinates(mode,anchor,literal)
            for truth in range(1,8):
                original = tuple((v >> truth) & 1 for v in literal)
                bad = forbidden_triples(field,original)
                g = len(minimum_reads(bad))
                locations = [i for i in range(3) if (truth >> i) & 1]
                if len(locations) == 2:
                    delta = locations[-1]-locations[0]
                    varying = 2*delta+3 if mode else delta+2
                    expected = varying-2
                    assert len(bad) == varying*(varying-1)*(varying-2)//6
                else:
                    expected = optimum if len(locations) == 3 else 0
                assert g == expected
                cnt["original full conditional activities"] += len(original)
    rows,unique = force_zero_fixture()
    for length in (0,2,7):
        tubes = ClauseTubes(rows,length)
        solution = tubes.extend(unique)
        for middle in (0,len(solution)//2,len(solution)):
            shifted = []
            for j,row in enumerate(tubes.rows):
                k = next(i for i,v in enumerate(row) if solution[abs(v)-1] ^ (v < 0))
                slot = 1 if j < middle else 0
                rotate = (k-slot)%3
                shifted.append(row[rotate:]+row[:rotate])
            assert not loss(shifted,solution)
            for mode in (False,True):
                counted = 0
                for row in shifted:
                    w = sum((solution[abs(v)-1] ^ (v < 0)) << i for i,v in enumerate(row))
                    for bad in (0,3,5,6,7):
                        u = w ^ bad
                        if u.bit_count() == 3:
                            counted += 5 if mode else 2
                        if u.bit_count() == 2:
                            delta = u.bit_length()-((u & -u).bit_length())
                            counted += 2*delta+1 if mode else delta
                assert counted == ((8*len(shifted)+2*middle) if mode else (3*len(shifted)+middle))
                cnt["complete exact physical read budgets"] += 1
            cnt["perfect printed rows on reordered inputs"] += native_words(shifted,solution)
            cnt["complete reordered words"] += 4
    return cnt


def isolation_and_scalar():
    cnt = Counter()
    for n in (1, 2, 3):
        domain = 1 << n
        universe = (1 << domain) - 1
        equations = [sum(int(((x & mask).bit_count() & 1) == b) << x for x in range(domain))
                     for mask in range(domain) for b in (0, 1)]
        fibers = Counter({universe: 1})
        chances = Counter()
        for k in range(1, n+2):
            nxt = Counter()
            for mask, count in fibers.items():
                for row in equations:
                    nxt[mask & row] += count
            fibers = nxt
            for sat in range(universe + 1):
                sizes = [((sat & mask).bit_count(), count) for mask, count in fibers.items()]
                denom = sum(fibers.values())
                size = sat.bit_count()
                assert F(sum(t*c for t,c in sizes), denom) == F(size, 2**k)
                assert F(sum(t*(t-1)*c for t,c in sizes), denom) == F(size*(size-1), 4**k)
                chances[sat] += F(sum(c for t,c in sizes if t == 1), denom)
                cnt["exact affine-hash moment pairs"] += 1
        assert not chances[0] and min(chances[s] for s in range(1,universe+1)) >= F(3,16)

    rows, word = force_zero_fixture()
    n = len(word)
    assert [w for w in product((0, 1), repeat=n) if loss(rows,w) == 0] == [tuple(word)]
    clauses = [tuple(-v if bit else v for v,bit in zip(row,corner)) for row in rows
               for corner in product((0,1),repeat=3) if sum(corner) != 1]
    old = sum(b << i for i,b in enumerate(word))
    rng = Random(66091)
    field = BinaryField(4)
    for decorated, anchor in product((False,True),(0,1)):
        root, last, blocks = print_native(clauses, decorated)
        width = (last-root)//len(blocks)
        witness = lift_word(clauses,old,decorated,anchor,False)
        marked = {root+i*width+rng.randrange(width) for i in range(len(blocks))}
        for density in (-1, 0, 1, 3):
            activities = []
            for j in range(last):
                b = (witness >> j) & 1
                pair = list((0,1) if b else (1,0))
                if density == -1 and j in marked:
                    pair[1-b] = rng.randrange(2,field.size)
                elif density > 0 and rng.randrange(3) < density:
                    pair[1-b] = rng.randrange(1,field.size)
                activities.append(tuple(pair))
            score = activities[root-1][anchor]
            for pair, b in zip(activities,word):
                score = field.multiply(score,pair[b])
            for i, clause in enumerate(clauses):
                truth = sum((word[abs(v)-1] ^ (v < 0)) << j for j,v in enumerate(clause))
                table = tuple((p >> truth) & 1 for p in printed_profiles(decorated,anchor))
                for pair in activities[root+i*width:root+(i+1)*width]:
                    table = contract_site(field,table,0,pair)
                score = field.multiply(score,table[0])
            assert isolated_native_score(field,rows,word,anchor,decorated,activities) == score
            assert density or score == 1
            assert density != -1 or score != 0
            cnt["whole isolated scalar replays"] += 1
            cnt["numbered physical activity pairs"] += last
            cnt["nonzero isolated scalars"] += bool(score)
    return cnt


if __name__ == "__main__":
    for check in (symbolic_controls,prediction_controls,native_budgets,isolation_and_scalar):
        print(check.__name__,dict(check()),flush=True)
