"""Compare optimal cyclic donor intervals and physical repair maps with literal source clauses."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from check_affine_xor_path_evidence import direct_loss, encode
from first_parity_at_an_interior_matching_prefix import formula_tables, tail_inventory
from recombining_shared_corner_particles import CornerParticles
from shared_corners_at_a_matching_prefix import CornerCycle, source


def signed_rows(g, demands, preferred, bridge_signs):
    rows = source(demands, preferred)
    return tuple(tuple(-v if g < abs(v) <= 2*g and bridge_signs[abs(v)-g-1] else v for v in r)
                 for r in rows)


def compare_optima():
    rng = Random(44057)
    plans = scores = results = negative = positive = 0
    for g, n in ((3, 2), (4, 3), (5, 2), (6, 2)):
        for case in range(6):
            requests = [(0, 1) if case % 2 == 0 else tuple(rng.choices((0, 1), k=2)) for _ in range(g)]
            rows = signed_rows(g, requests, rng.choices((0, 1), k=g), rng.choices((0, 1), k=g))
            cycle = CornerCycle(rows)
            bridges = tuple(range(g+1, 2*g+1))
            pool = [{v: rng.randrange(2) for v in range(1, 2*g+1)} for _ in range(n)]
            particles = CornerParticles(cycle, bridges, pool)
            opt = [4*g]*(g+1)
            cache = {}
            for donors in product(range(n), repeat=g):
                t = tuple(pool[j][p.terminal] for j, p in zip(donors, cycle.packets))
                v = tuple(pool[j][w] for j, w in zip(donors, bridges))
                if (t, v) not in cache:
                    word = dict(zip(range(1, 2*g+1), t+v))
                    costs = []
                    for z in product((0, 1), repeat=g):
                        word.update(zip(range(2*g+1, 3*g+1), z))
                        costs.append(direct_loss(rows, word))
                    cache[t, v] = min(costs)
                    scores += len(costs)
                count = max(1, sum(j != h for j, h in zip(donors, donors[1:]+donors[:1])))
                opt[count] = min(opt[count], cache[t, v])
                plans += 1
            for limit in range(1, g+1):
                result = particles.optimum(limit)
                assert result.loss == min(opt[1:limit+1]) == direct_loss(rows, result.word)
                assert result.intervals <= limit
                for i, j in enumerate(result.donors):
                    for v in (cycle.packets[i].terminal, bridges[i]):
                        assert result.word[v] == pool[j][v]
                negative += result.loss*8 >= 3*g
                positive += result.loss*8 < 3*g
                results += 1
    assert negative and positive
    return plans, scores, results, negative, positive


def threshold_witness():
    g = 48
    rows = signed_rows(g, [(0, 1)]*g, [i % 2 for i in range(g)], [int(i % 3 == 0) for i in range(g)])
    cycle = CornerCycle(rows)
    bridges = tuple(range(g+1, 2*g+1))
    pool = []
    for start in (0, 24):
        active = set(range(start, start+12, 2))
        pool.append(cycle.middle | {p.terminal: p.preferred ^ (i not in active) for i, p in enumerate(cycle.packets)})
    particles = CornerParticles(cycle, bridges, pool)
    single = particles.optimum(1)
    double = particles.optimum(2)
    fixed = particles.fixed_blocks(24)
    assert single.loss == 18 and double.loss == fixed.loss == 12
    assert particles.singleton_choices().loss == 12 and fixed.intervals == 2
    assert particles.fixed_blocks(8) is None
    return single.loss, double.loss, 3*g//8


def helper_maps():
    moves = max_distance = 0
    for y, preferred in product((0, 1), repeat=2):
        for signs in product((0, 1), repeat=4):
            bridge = tuple((-1 if b else 1)*(i+2) for i, b in enumerate(signs))
            for chosen in combinations(range(3), 2):
                rows = [(1 if not preferred else -1, bridge[j], bridge[j+1]) for j in chosen]
                guards = [(-6, v, 7+h) if side == 0 else (-(7+h), a, b)
                          for h, (v, a, b) in enumerate(rows) for side in (0, 1)]
                for values in product((0, 1), repeat=4):
                    if not all(any(values[abs(v)-2] == (v > 0) for v in row[1:]) for row in rows):
                        continue
                    for helpers in product((0, 1), repeat=2):
                        old = {1: 1-preferred, 6: y, 7: helpers[0], 8: helpers[1]}
                        old.update(zip(range(2, 6), values))
                        new = old | {1: preferred, 7: 1, 8: 1}
                        a = [encode([row], old) for row in guards]
                        b = [encode([row], new) for row in guards]
                        assert direct_loss(guards, old) == direct_loss(guards, new) == 0
                        assert 1+6*sum(v.bit_count()-u.bit_count() for u, v in zip(a, b)) == 1
                        dist = 1+6*sum((u^v).bit_count() for u, v in zip(a, b))
                        assert dist <= 97
                        max_distance = max(max_distance, dist)
                        moves += 1
    return moves, max_distance


def physical_words():
    outcomes = crossings = satisfying = failing = 0
    for reverse in (False, True):
        g = 3
        rows = signed_rows(g, [(0, 1)]*g, [0, 1, 0], [int(reverse), 0, 1])
        cycle = CornerCycle(rows)
        inst, early = cycle.instance(False)
        assert 60*early == len(inst.clauses) and 4*inst.cut == 3*len(inst.clauses)
        counts = Counter(abs(v) for row in inst.clauses[:early] for v in row)
        tail = tail_inventory(inst.clauses, early).crossing
        for v, truth in cycle.middle.items():
            assert (v if truth else -v) in tail and counts[v] <= 6
            crossings += 1
        pool = []
        for j in (0, 1):
            pool.append(cycle.middle | {p.terminal: p.preferred ^ int(not (reverse and j and i == 1))
                                        for i, p in enumerate(cycle.packets)})
        result = CornerParticles(cycle, range(g+1, 2*g+1), pool).optimum(2)
        assert result.loss == (1 if reverse else 2)
        satisfying += 8*result.loss < 3*g
        failing += 8*result.loss >= 3*g
        word = result.guarded_word(inst)
        assert direct_loss(inst.old, word) == inst.repeats*result.loss
        assert direct_loss(inst.clauses, word) == inst.repeats*result.loss
        codes = {vals: bytes((encode([(1, 2, 3)], dict(enumerate(vals, 1))) >> j) & 1
                             for j in range(7) for _ in range(6)) for vals in product((0, 1), repeat=3)}
        z = b"".join(codes[tuple(word[abs(v)]^(v < 0) for v in row)] for row in inst.clauses)
        assert z[:42*inst.cut:2] == z[1:42*inst.cut:2]
        for ids, allowed in formula_tables(inst.clauses):
            assert tuple(z[i] for i in ids) in allowed
            outcomes += 1
    return outcomes, crossings, satisfying, failing


def rates():
    assert 2**44*3**9 < 7**21 and 12**5 < 2**18
    checks = 0
    for lam in (F(1, 2**96), F(1, 2**120), F(1, 2**160)):
        one = lam/(1+lam)
        odds = []
        for error in (one, 2*one*(1-one)):
            t = (1-2*error)**24
            odds.append((1-t)/(1+t))
        low, high = odds
        assert high == 2*low/(1+low**2) and high < F(1, 2**89)
        # Directed bounds by 1-x <= exp(-x) and exp(x) <= 1/(1-x).
        pref_upper = high/(1-F(49, 500))
        bridge_lower = 1/(1+high/(1-F(145, 500)))
        ratio = (1-F(97, 500))*low/4
        pref_lower = ratio/(1+ratio)
        assert pref_upper/pref_lower < 12 and pref_lower > high/12 and bridge_lower**4 > F(15, 16)
        assert 2/(bridge_lower**4*pref_lower) < 32/high
        for n in range(8, 81, 8):
            j = n//8
            tail = sum(comb(4*j, h)*pref_lower**h*(1-pref_lower)**(4*j-h) for h in range(j+1, 4*j+1))
            type_term = (4*pref_lower)**j*(4*(1-pref_lower)/3)**(3*j)
            assert tail*(4*j+1) >= pref_lower*type_term
            checks += 1
    return checks


if __name__ == "__main__":
    print("Cyclic donor schedules, literal shared-word scores, optima, negative and positive", compare_optima(), flush=True)
    print("One donor loss, two-interval loss and strict registered threshold", threshold_witness(), flush=True)
    print("Two-helper repairs and maximum number of changed physical parities", helper_maps(), flush=True)
    print("Late formula tables, early bridge crossings, positive and negative completions", physical_words(), flush=True)
    print("Exact temperature and binomial type bounds", rates(), flush=True)
