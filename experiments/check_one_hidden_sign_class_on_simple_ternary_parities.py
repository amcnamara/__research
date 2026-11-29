"""Exact finite controls for the hidden parity gauge, its physical readout, and observable moments."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, prod, sqrt
from random import Random

from native_reprint_of_robust_matching_losses import excess, raw_parity_rows
from one_hidden_sign_class_on_simple_ternary_parities import (
    critical_test_parameters, cubic_kernel, distinct_parity_sample, estimate_numbered_model, observed_cubic_sign,
    observed_pasch_sign, orbit_loss, parity_clauses, pasch_sets, read_parities, recover_planted_word,
    rooted_pattern, rooted_votes, score, supplied_gauge_word, trim_short_boundaries,
)
from positive_wire_contraction_for_the_robust_row_mean import recover_source, row_estimate
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from signed_population_classes_on_robust_row_inputs import loss
from thermal_selector_parity_blocks import walsh


def orbit_controls():
    rng = Random(9831)
    costs = gauges = parsing = 0
    for n in (4,5,6,7):
        names = list(range(1,n+1))
        for planted in (False,True):
            secret = {v:rng.randrange(2) for v in names}
            eq = distinct_parity_sample(n, min(2*n,comb(n,3)-1), rng, secret if planted else None)
            old = list(parity_clauses(eq))
            rng.shuffle(old)
            assert read_parities([rng.sample(row,3) for row in old]) == eq
            parsing += len(old)
            words = [dict(zip(names,bits)) for bits in product(range(2),repeat=n)]
            values = [loss(old,word) for word in words]
            assert all(2*v == len(eq)-score(eq,w) for v,w in zip(values,words))
            degrees = Counter(v for row in eq for v in row)
            slice_floor = (1-F(len(eq),comb(n,3)))*sum(sqrt(j) for j in degrees.values())/432
            for gauge in words:
                buckets = defaultdict(list)
                for w,v in zip(words,values):
                    buckets[sum(w[i] != gauge[i] for i in names)].append(v)
                means = {k:F(sum(ls),len(ls)) for k,ls in buckets.items()}
                deviation = max(abs(F(v)-means[k]) for k,ls in buckets.items() for v in ls)
                assert float(deviation)+1e-15 >= slice_floor
                for w in words:
                    k = sum(w[i] != gauge[i] for i in names)
                    assert orbit_loss(eq,gauge,w) == means[k]
                    costs += 1
                chosen = supplied_gauge_word(eq,gauge)
                assert 0 <= loss(old,chosen)-min(values) <= deviation
                gauges += 1
    return costs, gauges, parsing


def exact_moment_controls():
    pasch = ((1,2,3),(1,4,5),(2,4,6),(3,5,6))
    root = ((1,4,5),(2,3,4),(2,3,5))
    fixtures = (pasch, root, pasch+((3,4,6),(1,2,5)), root+((1,2,6),(1,3,7)))
    moments = atoms = 0
    for edges in fixtures:
        names = sorted({v for row in edges for v in row})
        q = len(edges)
        total = len(names)
        dist = [0]*(1<<q)
        signed = [[0]*(1<<q) for _ in names]
        for raw in range(1<<total):
            word = {v:raw>>i&1 for i,v in enumerate(names)}
            code = sum((sum(word[v] for v in row)%2)<<j for j,row in enumerate(edges))
            for observed in range(1<<q):
                w = 7**(q-(observed^code).bit_count())
                dist[observed] += w
                for j,v in enumerate(names):
                    signed[j][observed] += (1-2*word[v])*w
                atoms += 1
        norm = (1<<total)*8**q
        transforms = [walsh(a) for a in (dist,*signed)]
        for mask in range(1<<q):
            degree = Counter(v for j,row in enumerate(edges) if mask>>j&1 for v in row)
            boundary = {v for v,k in degree.items() if k%2}
            for index, values in enumerate(transforms):
                goal = set() if not index else {names[index-1]}
                assert F(values[mask],norm) == (F(3,4)**mask.bit_count() if boundary == goal else 0)
                moments += 1
        assert sum(dist) == norm
    return moments, atoms


def pattern_controls():
    checked = embeddings = cuts = 0
    rng = Random(771)
    for n in (6,7,8,9):
        scopes = list(combinations(range(1,n+1),3))
        words = [None]+[rng.choice((-1,1)) for _ in range(n)]
        eq = {row:prod(words[i] for i in row) for row in scopes}
        events = set(pasch_sets(eq))
        assert len(events) == comb(n,6)*30
        if n <= 7:
            generic = {event for event in combinations(scopes,4) if cubic_kernel(event) is not None}
            assert events == generic
        assert observed_pasch_sign(eq) == observed_cubic_sign(eq,4,256) or (
            observed_pasch_sign(eq)[0] and observed_cubic_sign(eq,4,256)[0])
        checked += len(events)
    for t in (3,5,7,9,11):
        pattern = rooted_pattern(t)
        degrees = Counter(x for row in pattern for x in row)
        assert degrees[0] == 1 and all(k == 2 for x,k in degrees.items() if x)
        for j in range(1,t):
            for sub in combinations(pattern,j):
                free = set().union(*(set(row) for row in sub))-{0}
                assert len(free)*2 >= 3*j+1
                cuts += 1
        eq = {tuple(sorted(row)):rng.choice((-1,1)) for row in pattern}
        direct = {k:v for k,v in rooted_votes(eq,t).items() if v}
        assert set(direct) == {0} and direct[0]*prod(eq.values()) > 0
        embeddings += abs(direct[0])
    for n in (5,6,7):
        t = 3
        eq = distinct_parity_sample(n,min(16,comb(n,3)),rng)
        actual = rooted_votes(eq,t)
        expected = Counter()
        for mapping in permutations(range(1,n+1),5):
            rows = [tuple(sorted(mapping[v] for v in row)) for row in rooted_pattern(3)]
            if all(row in eq for row in rows):
                expected[mapping[0]] += prod(eq[row] for row in rows)
        assert actual == expected
        embeddings += sum(abs(v) for v in actual.values())
    for density in (F(1,8),F(1,2),F(1),F(2)):
        t,budget = critical_test_parameters(density)
        assert (2*density)**t*factorial(t//2)/(4*t) >= 2*budget
        assert F(4,budget*F(3,4)**(2*t)) < F(1,16)
    return checked, cuts, embeddings


def trimmed_controls():
    star = {(1,i,i+1) for i in range(2,14,2)}
    pasch = {(20,21,22),(20,23,24),(21,23,25),(22,24,25)}
    rooted = {(30,33,34),(31,32,33),(31,32,34)}
    pair = {(40,42,43),(41,42,43)}
    tested = 0
    for limit in range(2,7):
        retained, erased = trim_short_boundaries(star|pasch|rooted|pair,limit)
        assert set(retained) == star and pair.issubset(erased)
        if limit >= 3:
            assert rooted.issubset(erased)
        if limit >= 4:
            assert pasch.issubset(erased)
        for k in range(1,limit+1):
            for sub in combinations(retained,k):
                counts = Counter(v for e in sub for v in e)
                assert sum(d%2 for d in counts.values()) >= 3
                tested += 1
    return tested


def recovery_and_physical():
    rng = Random(22)
    recovered = raw_count = strict = 0
    for n in (15,20,25):
        word = {v:rng.randrange(2) for v in range(1,n+1)}
        eq = distinct_parity_sample(n,comb(n,3)*3//4,rng,word)
        found = recover_planted_word(eq,3,rng)
        assert found == word
        checked = loss(list(parity_clauses(eq)),found)
        assert checked*32 < 3*len(eq)*4
        recovered += n
        strict += 1
    fixtures = [((1,2,3),), ((1,2,3),(1,3,4))]
    for scopes in fixtures:
        for labels in product((-1,1),repeat=len(scopes)):
            eq = dict(zip(scopes,labels))
            old = list(parity_clauses(eq))
            lift = RobustMatchingLift(old,13)
            value, hits, planted = estimate_numbered_model(raw_parity_rows(lift))
            source, gates, rows = recover_source(raw_parity_rows(lift))
            assert not hits and not planted and gates == 14*len(eq)
            assert value == row_estimate(len(old),gates,rows,F(len(eq),2))[0]
            parsed = read_parities(source)
            old_names = sorted({v for row in parsed for v in row})
            rebuilt = RobustMatchingLift(source,13)
            for bits in product(range(2),repeat=len(old_names)):
                word = dict(zip(old_names,bits))
                assert excess(lift,rebuilt.encode(word)) == len(eq)-score(parsed,word)
            raw_count += rows
    for native_rows in (8480,39920):
        assert F(5,64)+2*(1+F(5,96))/497+native_rows*(F(1,1<<22)+F(1,1<<123)) < F(1,8)
        assert F(15,64)-native_rows*F(1,1<<22) > F(1,8)
    return recovered, strict, raw_count


if __name__ == "__main__":
    print("All gauge-word orbit sums, endpoint guarantees and parsed literal rows", orbit_controls())
    print("Exact hidden-label and named-bit moments, integer likelihood atom contributions", exact_moment_controls())
    print("Distinct Pasches, proper rooted cuts, rooted embedding controls", pattern_controls())
    print("Surviving small boundaries on the connected trimmed scopes", trimmed_controls())
    print("Recovered planted signs, verified words and actual parity rows", recovery_and_physical())
