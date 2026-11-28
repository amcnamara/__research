"""Exact tree bounds, native transitions, pinned head tilts and cold-start controls."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_residual_character_expanders import graph_rows
from conditional_bits_on_verified_character_words import head_counts
from refreshing_verified_expander_pairs import VerifiedPairWalk


def uniqueness_certificate():
    worst = F(0)
    for interval in range(32):
        left, right = F(interval, 32), F(interval+1, 32)
        activity = 2*right/(1+right)
        for degree in range(1, 8):
            low, high = F(0), F(1)
            for _ in range(16):
                middle = (low+high)/2
                if activity*((1+right*middle)/(1+middle))**degree > middle:
                    low = middle
                else:
                    high = middle
            upper = degree*(1-left)*high/((1+high)*(1+left*high))
            assert upper < F(4, 5)
            worst = max(worst, upper)
    return 32*7, worst


def literal_kernel(walk):
    n = walk.n
    rows = graph_rows(n, walk.edges, False)
    states = {}
    for a, b in product(range(1 << n), repeat=2):
        loss = direct_loss(rows, walk.old_word(a, b))
        assert loss == walk.loss(a, b)
        if 16*loss < len(rows):
            states[a, b] = loss
    counts = Counter(a for a, _ in states)
    assert counts == head_counts(n, walk.edges)
    assert len({walk.character_word(a, b) for a, b in states}) == len(states)
    neighbors = {}
    projected = Counter()
    conditional_checks = 0
    for (a, b), loss in states.items():
        row = Counter()
        for i in range(n):
            bit = 1 << i
            options = walk.choices(a, b, loss, i)
            brute = [(aa, bb, states[aa, bb])
                     for aa in (a & ~bit, a | bit) for bb in (b & ~bit, b | bit) if (aa, bb) in states]
            assert sorted(brute) == sorted(options)
            assert 4 % len(options) == 0
            for aa, bb, _ in options:
                row[aa, bb] += 4//len(options)
            conditional_checks += 1
        assert sum(row.values()) == 4*n
        for (aa, _), value in row.items():
            projected[a, aa] += value
        neighbors[a, b] = row
    for state, row in neighbors.items():
        assert all(neighbors[dest][state] == value for dest, value in row.items())
    moves = 0
    for (a, aa), flow in projected.items():
        if a == aa:
            continue
        assert flow == projected[aa, a]
        assert flow >= F(counts[a]*counts[aa], counts[a]+counts[aa])
        moves += 1

    weights = {(0, 0): 1}
    denom = 1
    last = 25*n
    for step in range(last+1):
        assert (len(weights) == len(states)) == (step >= walk.cap)
        if step == last:
            break
        advanced = defaultdict(int)
        for state, weight in weights.items():
            for dest, multiplicity in neighbors[state].items():
                advanced[dest] += weight*multiplicity
        weights = advanced
        denom *= 4*n
    size = len(states)
    assert sum(weights.values()) == denom
    assert all(3*denom <= 4*size*weight <= 5*denom for weight in weights.values())
    moment = sum(F(denom, size*size*weight) for weight in weights.values())
    assert 1 <= moment <= F(4, 3)
    return len(states), conditional_checks, moves, last, float(moment)


def pinned_tilts(walk):
    n = walk.n
    hard = head_counts(n, walk.edges)
    results = 0
    worst_norm = F(0)
    for z in (F(1, 6), F(1, 2), F(4, 5), F(1)):
        soft = {}
        accept = {}
        for a in range(1 << n):
            base = walk.head_cost(a)
            r = n-a.bit_count()
            s = walk.cap-base
            soft[a] = 2**a.bit_count()*z**base*(1+z)**r
            # Compute the correction by summing actual conditional binomial outcomes.
            q = z/(1+z)
            accept[a] = sum(comb(r, j)*q**j*(1-q)**(r-j)*z**(s-j)
                            for j in range(min(r, s)+1))
            assert soft[a]*accept[a] == z**walk.cap*hard.get(a, 0)
        for pin in product((-1, 0, 1), repeat=n):
            mask = sum(1 << i for i, x in enumerate(pin) if x >= 0)
            wanted = sum(1 << i for i, x in enumerate(pin) if x == 1)
            live = [a for a in soft if a & mask == wanted]
            target = sum(hard.get(a, 0) for a in live)
            if not target:
                continue
            total = sum(soft[a] for a in live)
            mean = sum(soft[a]*accept[a] for a in live)/total
            for a in live:
                assert F(hard.get(a, 0), target) == (soft[a]/total)*(accept[a]/mean)
            for i in range(n):
                if pin[i] >= 0:
                    continue
                for bit in (0, 1):
                    group = [a for a in live if a >> i & 1 == bit]
                    conditional = sum(soft[a]*accept[a] for a in group)/sum(soft[a] for a in group)
                    assert F(sum(hard.get(a, 0) for a in group), target) == (
                        sum(soft[a] for a in group)/total*conditional/mean)
                    results += 1
            # Exact absolute row-sum bound on the finite normalized covariance spectrum.
            for i in range(n):
                one = sum(hard.get(a, 0) for a in live if a >> i & 1)
                if not 0 < one < target:
                    continue
                norm = F(0)
                for j in range(n):
                    both = sum(hard.get(a, 0) for a in live if a >> i & a >> j & 1)
                    other = sum(hard.get(a, 0) for a in live if a >> j & 1)
                    norm += abs(F(both*target-one*other, one*(target-one)))
                worst_norm = max(worst_norm, norm)
    return results, worst_norm


def matched_expander_tilts():
    walk = VerifiedPairWalk.margulis(4)
    n = walk.n
    hard = head_counts(n, walk.edges)
    records = [(a, walk.head_cost(a), n-a.bit_count()) for a in range(1 << n)]
    denominator = 4096
    max_power = n+len(walk.edges)
    largest_density = F(0)
    smallest_site_ratio = F(1)
    brackets = comparisons = 0
    for mask, wanted in ((0, 0), (1, 1), (17, 16), (15, 0), (255, 5), (32767, 0)):
        live = [row for row in records if row[0] & mask == wanted]
        strata = Counter((c, r) for _, c, r in live)

        def soft_weights(t):
            return {(c, r): (1 << (n-r))*t**c*(t+denominator)**r*denominator**(max_power-c-r)
                    for c, r in strata}

        def above(t):
            weights = soft_weights(t)
            return sum(count*weights[c, r]*((c-walk.cap)*(t+denominator)+r*t)
                       for (c, r), count in strata.items()) >= 0

        if above(denominator):
            bottom, top = 0, denominator
            while top-bottom > 1:
                mid = (top+bottom)//2
                if above(mid):
                    top = mid
                else:
                    bottom = mid
            assert not above(bottom) and above(top)
            brackets += 1
        else:
            top = denominator
        weights = soft_weights(top)
        soft_sum = sum(count*weights[key] for key, count in strata.items())
        hard_sum = sum(hard.get(a, 0) for a, _, _ in live)
        for c, r in strata:
            mass = (1 << (n-r))*sum(comb(r, j) for j in range(min(r, walk.cap-c)+1))
            largest_density = max(largest_density, F(mass*soft_sum, hard_sum*weights[c, r]))
        for i in range(n):
            if mask >> i & 1:
                continue
            soft_bit = [0, 0]
            hard_bit = [0, 0]
            for a, c, r in live:
                bit = a >> i & 1
                soft_bit[bit] += weights[c, r]
                hard_bit[bit] += hard.get(a, 0)
            for x in (0, 1):
                ratio = F(hard_bit[x]*soft_sum, soft_bit[x]*hard_sum)
                smallest_site_ratio = min(smallest_site_ratio, ratio)
                comparisons += 1
    assert largest_density < F(1691, 1000) and smallest_site_ratio > F(736, 1000)
    return len(records), brackets, comparisons, float(largest_density), float(smallest_site_ratio)


def printed_controls():
    rng = Random(878091)
    replays = characters = 0
    for side in (4, 8, 12):
        walk = VerifiedPairWalk.margulis(side)
        rows = graph_rows(walk.n, walk.edges, False)
        coefficients = [c for neighbors in walk.neighbors for c in (-2-2*neighbors.bit_count(), -2, -2)]
        coefficients += [2]*len(walk.edges)
        for steps in (0, walk.cap, 5*walk.n, 20*walk.n, walk.n**2):
            a, b = walk.draw(steps, rng)
            old = walk.old_word(a, b)
            failures = direct_loss(rows, old)
            assert 16*failures < len(rows) and failures == walk.loss(a, b)
            word = walk.character_word(a, b)
            assert word[:3*walk.n] == tuple(old[i] for i in range(1, 3*walk.n+1))
            assert word[3*walk.n:] == tuple((a >> i ^ a >> j) & 1 for i, j in walk.edges)
            assert 6*walk.n+2*len(walk.edges)+sum(c*(1-2*x) for c, x in zip(coefficients, word)) == 8*failures
            replays += 1
            characters += len(word)
    return replays, characters


if __name__ == "__main__":
    boxes, bound = uniqueness_certificate()
    print(f"{boxes} rigorous degree-temperature boxes, largest derivative upper {bound} ({float(bound):.7f})")
    for n, edges in ((3, [(0, 1), (1, 2)]), (4, list(combinations(range(4), 2))),
                     (5, [(i, (i+1) % 5) for i in range(5)]),
                     (6, [(0, i) for i in range(1, 6)])):
        walk = VerifiedPairWalk(n, edges)
        print(f"{n} sites, feasible words, site conditionals, projected moves, steps, moment: {literal_kernel(walk)}")
        checked, norm = pinned_tilts(walk)
        print(f"{checked} pinned tilt comparisons, largest covariance row sum {norm}")
    print("Printed head masks, tilt brackets, pinned values, extreme density ratios:", matched_expander_tilts())
    print("Printed expander runs and emitted characters:", printed_controls())
