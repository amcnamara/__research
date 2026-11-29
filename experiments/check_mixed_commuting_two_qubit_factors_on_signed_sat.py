"""Price every mixed type, both saddle strategies, commuting reblockings and native words."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from check_qubit_thresholds_for_classical_sat_rounding import hidden_scores
from coupled_two_qubit_tables_for_strict_pauli_lines import pair_bit
from mixed_commuting_two_qubit_factors_on_signed_sat import (
    DENOM, KINDS, free_pivot_prices, group_mean, local_orbits, matchings, mixed_bit,
    mixed_word, orbit_scores, response_choices, two_population_game, type_price,
)
from rounding_named_pauli_clause_measurements import ordinary_loss


def orbit_checks():
    tests, types, signs, orbits = local_orbits()
    singles, pairs, _, _, frames = orbit_scores()
    mixed = orbit_scores('mixed')[1]
    assert [len(orbits[t]) for t in KINDS] == [90, 1, 15, 15, 15]
    neighbors = {q: {tests[i][0] for i in orbits['line'] if tests[i][2] == q} for q in range(1, 16)}
    assert all(left & right for left, right in product(neighbors.values(), repeat=2))
    # Check multiplicities of every ordered input, including the three repeated-axis locations.
    for i, t in enumerate(types):
        visited = Counter(fr[1][i] for fr in frames)
        assert visited == {j: 720//len(orbits[t]) for j in orbits[t]}
    assert [F(singles[t], DENOM) for t in KINDS] == [F(3, 5), 1, 1, 1, 1]
    for i, a in enumerate(KINDS):
        for j, b in enumerate(KINDS):
            if i == 0 or j == 0:
                wanted = (F(343, 675), F(7, 15), F(1, 25), F(1, 25), F(1, 25))[max(i, j)]
            else:
                wanted = F(19, 75) if i != j and min(i, j) > 1 else 1
            assert F(pairs[a, b], DENOM) == wanted
            other = ((F(103, 225), F(3, 5), F(41, 75), F(41, 75), F(41, 75))[max(i, j)]
                     if min(i, j) == 0 else F(3, 5) if i != j and min(i, j) > 1 else F(1))
            assert F(mixed[a, b], DENOM) == other
    # Fix the other data, and maximize the arbitrary pivot bit independently at every point.
    for response in ('strict', 'mixed'):
        for a, b in (('line', 'line'), ('line', 'zero-c'), ('zero-c', 'line')):
            load = Counter()
            for i in orbits[a]:
                for j in orbits[b]:
                    p, q, z = tests[i]
                    x, y, w = tests[j]
                    load[z, w] += signs[i]*signs[j]*(1-2*(mixed_bit(p,x,response)^mixed_bit(q,y,response)))
            n = len(orbits[a])*len(orbits[b])
            if response == 'mixed' and a == b == 'line':
                fixed = Counter(v*(1-2*mixed_bit(*q, response)) for q, v in load.items())
                assert fixed == {20: 108, 16: 72, 12: 36, -4: 9}
                assert F(sum(map(abs, load.values())), n) == F(7, 15)
            else:
                expected = orbit_scores(response)[1][a, b]
                assert sum(abs(v) for v in load.values()) == n*F(expected, DENOM)
                assert all(v*(1-2*mixed_bit(*q, response)) > 0 for q, v in load.items())
    # On a single-defect orbit the optimal arbitrary axis response genuinely uses its signs.
    strict = orbits['line']
    total = 0
    for reverse in (False, True):
        v = [sum(signs[i]*(1-2*((pair_bit(z, tests[i][0]) ^ pair_bit(z, tests[i][1]))
                                  if reverse else (pair_bit(tests[i][0], z) ^ pair_bit(tests[i][1], z))))
                 for i in strict if tests[i][2] == q for z in range(1, 16)) for q in range(1, 16)]
        assert max(sum(a*(1-2*((w >> j) & 1)) for j, a in enumerate(v))
                   for w in range(1 << 15)) == sum(map(abs, v)) == 54
        total += 1 << 15
    groups = tuple(matchings(tuple(range(4))))
    legal = 0
    ceiling = F(0)
    floor = F(1)
    for kinds in product(KINDS, repeat=4):
        if 'line' not in kinds and len(set(kinds)-{'identity'}) <= 1:
            continue
        legal += 1
        row = [type_price(kinds, g) for g in groups]
        ceiling = max(ceiling, max(row))
        if kinds.count('line') == 3:
            assert max(row) >= F(343, 1125)
        if kinds.count('line') <= 3:
            for g in (g for g in groups if len(g) == 2):
                candidate = prod(F(group_mean(pair, 'mixed', kinds), DENOM) for pair in g)
                floor = min(floor, candidate)
    assert legal == 579 and len(groups) == 10 and ceiling == 1
    assert floor == F(4223, 16875) == F(1,4)+F(17,67500)
    strict, mixed, alpha, gamma, value = two_population_game()
    assert alpha == F(317, 617) and gamma == F(486, 617) and value == F(66177, 385625)
    assert all(alpha*x+(1-alpha)*y <= value for x, y in zip(strict, mixed))
    assert (1-gamma)*strict[0]+gamma*strict[1] == (1-gamma)*mixed[0]+gamma*mixed[1] == value
    for deficient in range(4):
        kinds = tuple('zero-c' if j == deficient else 'line' for j in range(4))
        singly = [g for g in groups if len(g) == 3]
        assert sum(type_price(kinds, g) for g in singly)/6 == mixed[1]
    prices = free_pivot_prices()
    w, h = F(773, 913), F(643, 913)
    v = F(45913, 205425)
    assert all(w*x+(1-w)*y <= v for x, y in prices.values())
    assert all(h*t+(1-h)*s == v for t, s in zip(prices['TT'], prices['UT']))
    assert F(773*90**4, 773*90**4+210*4*15*90**3) == w
    return 2*len(tests)**2, len(tests)*len(frames), total, legal, floor, (1-value)/8, (1-v)/8


def commuting_rank():
    tests, _, _, orbits = local_orbits()
    rng = Random(141)
    pivots = {}
    rounds = 0
    pairs = tuple(combinations(range(16), 2))
    while len(pivots) < 116 and rounds < 4096:
        ab = [tests[rng.choice(orbits['line'])] for _ in range(4)]
        a, b, _ = [sum(v << (4*j) for j, v in enumerate(x)) for x in zip(*ab)]
        z = sum((((a >> i) & (b >> j)) ^ ((b >> i) & (a >> j))) % 2 << k
                for k, (i, j) in enumerate(pairs))
        for t in range(4):
            local = sum(1 << pairs.index((4*t+j, 4*t+j+2)) for j in range(2))
            assert (local & z).bit_count() % 2 == 0
        while z and z.bit_length()-1 in pivots:
            z ^= pivots[z.bit_length()-1]
        if z:
            pivots[z.bit_length()-1] = z
        rounds += 1
    assert len(pivots) == 116
    return rounds, len(pivots)


class ContextFormula:
    def __init__(self, rng):
        self.rng = rng
        self.rows = []
        self.operators = {}
        self.names = {}
        self.contexts = []
        self.plant = {}

    def site(self, key, digits):
        if key not in self.names:
            name = len(self.names)+1
            self.names[key] = name
            self.operators[name] = digits, self.rng.randrange(2)
            self.plant[name] = self.rng.randrange(2)
        return self.names[key]

    def add(self, row):
        tests, _, signs, _ = local_orbits()
        digits = list(zip(*(tests[j] for j in row)))
        n = len(self.contexts)
        a = self.site(('private', n), digits[0])
        b = self.site(('right', digits[1]), digits[1])
        q = self.site(('pivot', digits[2]), digits[2])
        parity = (sum(signs[x] < 0 for x in row) + sum(self.operators[v][1] for v in (a,b,q))) % 2
        self.plant[a] = parity ^ self.plant[b] ^ self.plant[q]
        self.contexts.append((a, b, q, parity))
        for bits in product(range(2), repeat=3):
            if sum(bits) % 2 != parity:
                self.rows.append(tuple(-v if bit else v for v, bit in zip((a,b,q), bits)))

    def common_response(self, groups, responses):
        word = {}
        desired = defaultdict(Counter)
        for a, b, q, parity in self.contexts:
            for v in (a, b):
                if v not in word:
                    digits, sign = self.operators[v]
                    word[v] = sign ^ (sum(mixed_bit(digits[g[0]], digits[g[1]], t)
                                          for g, t in zip(groups, responses) if len(g) == 2) % 2)
            desired[q][parity ^ word[a] ^ word[b]] += 1
        for q, counts in desired.items():
            word[q] = int(counts[1] > counts[0])
        lost = sum(min(c[0], c[1]) for c in desired.values())
        assert ordinary_loss(self.rows, word) == lost
        return word, lost


def native_controls():
    tests, _, _, orbits = local_orbits()
    rng = Random(817913)
    good = ContextFormula(rng)
    for i in range(350):
        k = 2+i % 2
        kind = KINDS[1+i//2 % 4]
        good.add([rng.choice(orbits[kind if j == k else 'line']) for j in range(4)])
    good.rows = list(map(tuple, good.rows))
    rng.shuffle(good.rows)
    got, lost, bias, groups = mixed_word(good.rows, good.operators)
    assert ordinary_loss(good.rows, good.plant) == 0 and bias >= F(343, 1125)
    assert 32*lost < 3*len(good.rows)
    lifted = hidden_scores(good.rows, got, 331)
    varying = ContextFormula(rng)
    for i in range(480):
        omitted = i % 4
        kind = KINDS[2+(i//4) % 3]
        varying.add([rng.choice(orbits[kind if j == omitted else 'line']) for j in range(4)])
    candidate, _, guaranteed, chosen = mixed_word(varying.rows, varying.operators)
    assert guaranteed == F(4223, 16875) and all(t == 'mixed' for _, t in chosen)
    varied = hidden_scores(varying.rows, candidate, 410)

    # Deliberately restrict the pivot support in this finite native test. The
    # full dual proof separately integrates every pivot direction and all frames.
    hard = ContextFormula(rng)
    strict = orbits['line']
    by_q = {v: [t for t in strict if tests[t][2] == v] for v in range(1, 16)}
    phases = local_orbits()[2]
    weak = [q for q, ts in by_q.items() if abs(sum(phases[t] for t in ts)) == 2]
    cost = {}
    for a, b in product(weak, repeat=2):
        cost[a, b] = abs(sum(phases[i]*phases[j]*(1-2*(
                pair_bit(tests[i][0], tests[j][0]) ^ pair_bit(tests[i][1], tests[j][1])))
                             for i in by_q[a] for j in by_q[b]))
    parts = tuple(matchings(tuple(range(4))))
    two_pairs = [g for g in parts if len(g) == 2]
    dense = [q for q in product(weak, repeat=4)
             if all(prod(cost[q[i], q[j]] for i, j in g) <= 216 for g in two_pairs)]
    assert len(dense) >= 4
    for i in range(16):
        digits = list(dense[i % len(dense)])
        zero = None if i < 8 else i % 4
        for _ in range(78):
            hard.add([rng.choice(by_q[q] if j != zero else orbits['zero-c']) for j, q in enumerate(digits)])
    assert ordinary_loss(hard.rows, hard.plant) == 0
    prices = [((g, r), *hard.common_response(g, r)) for g in parts for r in response_choices(g)]
    assert min(z for _, _, z in prices)*32 > 3*len(hard.rows)
    best = min(prices, key=lambda item: item[2])
    negative = hidden_scores(hard.rows, best[1], 661)
    exact = hidden_scores(hard.rows, hard.plant, 661)
    return (len(good.rows), groups, bias, lifted), (len(varying.rows), guaranteed, varied), (
        len(hard.rows), len(prices), min(z for _, _, z in prices), max(z for _, _, z in prices),
        negative, exact)


if __name__ == '__main__':
    print('Mixed tests, frame images, axis alternatives, admitted types, dual loss:', orbit_checks())
    print('Full strict-orbit wedge-rank certificate:', commuting_rank())
    good, varying, hard = native_controls()
    print('Shared strict pair with changing deficient coordinates:', good)
    print('Three strict factors with the identity in every possible position:', varying)
    print('Canonical responses with free pivots and direct full signed completions:', hard)
