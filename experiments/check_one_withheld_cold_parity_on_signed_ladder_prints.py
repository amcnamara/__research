"""Finite cold prefix identities, information margins and concealed ladder backtraces."""

from fractions import Fraction as F
from math import exp, log, prod
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from cold_parity_prefixes_on_hidden_signed_ladders import (
    SignedLadder, online_cold_trial, restricted_omitted_probability,
)
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from shortened_currents_and_sampled_star_equations import near_square_sample
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import parity


def constants():
    w = F(1, 256)
    q = F(5035, 10000) + F(4965, 10000)*w
    exponent = -log(2)-1.04*(log(float(q))+log(256)/10000)
    yes = 1.041*log(256)/2000000
    bias = -log(2)-1.04*.9999*log(float((1+w)/2))-yes
    assert exponent > .0158 and yes < .000003 and bias > .0235
    assert (.0235-1.041*.01)/log(2) > .018
    failure = .0000101
    signed_yes = (1-failure)*.0235/1.041-failure
    signed_no = (.007+1.041/59522)/(1-1.041/59522)+1e-9
    assert signed_yes > .0225 and signed_no < .00703
    assert signed_yes-2*1.041/59522-1e-9 > .0224
    assert 2*255**100*10000**100 < 257**100*9992**100
    assert 514**50000 > (225**21*289**29)**1000*2**49050
    assert 1/(1.04*.9999) < .962
    information = lambda t: -t*log(t, 2)-(1-t)*log(1-t, 2)
    assert information(.001) < .012 and .962+.012+.004 < .981
    tail = (1-float(w))**4097/(4097*float(w)*log(256))
    assert tail < 2e-9
    return exponent, bias, 255/log(256), tail


def general_prefixes(rng):
    tested = 0
    for n in range(2, 8):
        for _ in range(8):
            m = n+5
            rows = [rng.randrange(1, 1 << n) for _ in range(m)]
            target = rng.getrandbits(m)
            masses = [1]*(1 << n)
            ratios = []
            for i, row in enumerate(rows):
                wrong = [parity(row & x) ^ ((target >> i) & 1) for x in range(1 << n)]
                p = F(sum(a*b for a, b in zip(wrong, masses, strict=True)), sum(masses))
                updated = [v*(1 if miss else 256) for v, miss in zip(masses, wrong, strict=True)]
                ratio = F(sum(updated), 256*sum(masses))
                assert ratio == 1-F(255, 256)*p
                assert ratio == F(257, 512)*(1+F(255, 257)*(1-2*p))
                ratios.append(ratio)
                masses = updated
                tested += 1
            assert prod(ratios) == F(sum(masses), 2**n*256**m)
    for p in (0., .15, .5, .99, 1.):
        target = -log(1-255*p/256)
        series = sum((255*p/256)**k/k for k in range(1, 4097))
        assert abs(series-target) < 1e-8
        steps = 8192
        step = log(256)/steps
        left = 0.0
        for j in range(steps):
            v = exp(-step*j)
            left += step*p*v/(1-p+p*v)
        assert abs(left-target) <= step+1e-12
    return tested


def online_selection(rng):
    rows = [3, 5, 9, 17, 6, 10, 18, 12, 20, 24]*3
    h = rng.getrandbits(len(rows))
    seen = set()
    def prediction(earlier, marked):
        seen.add(len(earlier))
        assert marked in rows and all(row in rows and bit in (0, 1) for row, bit in earlier)
        return 0
    outcomes = [online_cold_trial(rows, h, 5, rng, prediction, cap=2) for _ in range(300)]
    assert set(outcomes) == {-1, 0, 1} and min(seen) == 0
    for _ in range(150):
        draw = rng.sample(range(len(rows)), 12)
        counts, total = [0]*5, [0]*5
        rejected = []
        for i in draw:
            sites = [v for v in range(5) if (rows[i] >> v) & 1]
            for v in sites:
                total[v] += 1
            if any(counts[v] >= 3 for v in sites):
                rejected.append(i)
            else:
                for v in sites:
                    counts[v] += 1
        assert all(any(total[v] > 3 and (rows[i] >> v) & 1 for v in range(5)) for i in rejected)


def ladder_rows(length, repeats):
    if length < 5 or repeats < 4 or repeats % 2:
        raise ValueError("the marked ladder needs five rungs and an even repetition at least four")
    edges = []
    for i in range(length):
        edges.extend(((2*i, 2*i+1), (2*i, 2*((i+1) % length)),
                      (2*i+1, 2*((i+1) % length)+1)))
    pivot_count = len(edges)*repeats
    def site(g, k):
        return pivot_count+1+30*g+k
    rows = []
    for i, (u, v) in enumerate(edges):
        for c in range(repeats):
            p = 1+i*repeats+c
            flip = (-1)**(c % 2)
            for k in range(30):
                partner = 1-k if c >= repeats-2 and k < 2 else k
                a = flip*site(u, k)
                if i != 1 and k == 0:
                    a = -a
                rows.append((p if k < 15 else -p, a, -flip*site(v, partner)))
    return rows


def direct_mass(factors, n):
    return sum(prod(pair[((x >> a) ^ (x >> b)) & 1] for (a, b), pair in factors.items())
               for x in range(1 << n))


def physical(rng, decorated):
    w = F(1, 256)
    length, repeats = 5, 22
    packs = print_native(ladder_rows(length, repeats), decorated)[2]
    hidden, _ = transformed([clause for pack in packs for clause in pack], rng)
    source, kind, mapping = recover_printed_junctions(hidden)
    checks = SignedFourChecks(source)
    reader = SignedLadder(checks)
    signed = {}
    for v in checks.sites:
        signed[v] = [0, 0]
    for slots in checks.slots.values():
        for lit in slots:
            signed[abs(lit)][lit < 0] += 1
    assert set(tuple(c) for c in signed.values()) == {(33, 33)}
    groups = {e:[] for e in reader.edges}
    for i, e in enumerate(reader.edges):
        groups[e].append(i)
    assert len(groups) == 3*length and all(len(g) == repeats for g in groups.values())
    assert all(len({(reader.target >> i) & 1 for i in g}) == 1 for g in groups.values())
    name = {v:i for i, v in enumerate(checks.sites)}
    rows = [sum(1 << name[abs(v)] for v in checks.slots[p]) for p in checks.pivots]
    _, selected = near_square_sample(rows, len(name), rng)
    assert len(selected) == 312 and len(reader.bundles) == 10
    one = [g[0] for g in groups.values()]
    candidates = []
    for query in one:
        active = [i for i in one if i != query]
        # The query edge has no active copy. Keep a genuinely inconsistent remaining cycle.
        if max(sum((((x >> reader.edges[i][0]) ^ (x >> reader.edges[i][1])
                     ^ (reader.target >> i)) & 1) == 0 for i in active)
               for x in range(1 << len(reader.bundles))) == len(active):
            continue
        prob = reader.mismatch(active, query, w)
        candidates.append((abs(prob-F(1, 2)), query, prob))
    _, query, prob = max(candidates)
    assert prob < F(1, 100) or prob > F(99, 100)
    prefix = [i for i in one if i != query]
    chosen = []
    for active in (prefix, selected):
        factors = reader.factors(active, w)
        total, bundle = reader.solve(factors, rng)
        assert direct_mass(factors, len(reader.bundles)) == total
        e = reader.edges[query]
        restricted = factors.copy()
        restricted[e] = factors[e].copy()
        restricted[e][(reader.target >> query) & 1] = 0
        miss = reader.mismatch(active, query, w)
        assert miss == F(direct_mass(restricted, 10), total)
        records = [(rows[i], (reader.target >> i) & 1) for i in active]
        unsigned = restricted_omitted_probability(records, rows[query], w)
        assert unsigned == (1-miss if (reader.target >> query) & 1 else miss)
        native, raw = reader.native_preimage(bundle)
        _physical_word(hidden, source, kind, mapping, raw, native)
        assert native == 0
        high = {v:1 ^ raw[v] for v in checks.sites}
        assert all(sum(high[v] for v in g) % 2 == bundle[j] for j, g in enumerate(reader.bundles))
        chosen.append((len(active), native))
    for k in range(len(one)):
        active = one[:k]
        prob_one = restricted_omitted_probability([(rows[i], (reader.target >> i) & 1) for i in active],
                                                  rows[one[k]], w)
        miss = reader.mismatch(active, one[k], w)
        assert prob_one == (1-miss if (reader.target >> one[k]) & 1 else miss)
    return len(hidden), (len(groups), 2*length-1, length+1), float(prob), chosen


if __name__ == "__main__":
    rng = Random(697532)
    print("Cold free-energy exponents, expected bit count and capped tail", constants(), flush=True)
    print("Exact fixed-prefix ratios and discrete marked temperatures", general_prefixes(rng), flush=True)
    online_selection(rng)
    for decorated in (False, True):
        print("Hidden ladder, distinct rows/rank/corank, cold withheld bit, prefix and native costs",
              physical(rng, decorated), flush=True)
