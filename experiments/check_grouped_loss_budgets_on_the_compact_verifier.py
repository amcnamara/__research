"""Signed repeated contacts, exact grouped sublevels and the verifier-budget constants."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import exp, prod
from random import Random

from check_cost_of_avoiding_local_loss_ceilings import equal_marks, upper_root
from check_modes_of_whole_component_failure_priors import literal_masks


def repeat_charge(rows):
    """Compute the signed graph price in quarter-row units."""
    totals = Counter(abs(p) for p, _, _ in rows)
    repeated = {p for p, n in totals.items() if n > 1}
    neighbors = defaultdict(list)
    for p, a, b in rows:
        neighbors[abs(a)]
        neighbors[abs(b)]
        if abs(p) in repeated:
            delta = 1 ^ int(a < 0) ^ int(b < 0)
            neighbors[abs(a)].append((abs(b), delta))
            neighbors[abs(b)].append((abs(a), delta))
    root, label, pinned = {}, {}, set()
    for start in neighbors:
        if start in root:
            continue
        root[start], label[start] = start, 0
        stack = [start]
        while stack:
            u = stack.pop()
            for v, delta in neighbors[u]:
                if v not in root:
                    root[v], label[v] = start, label[u] ^ delta
                    stack.append(v)
                elif label[v] != label[u] ^ delta:
                    pinned.add(start)
    signs = Counter(p for p, _, _ in rows)
    touched = {abs(p) for p, a, _ in rows if abs(p) in repeated and root[abs(a)] in pinned}
    repetitions = sum((max if p in touched else min)(signs[p], signs[-p]) for p in repeated)
    both = one = equal = 0
    for p, a, b in rows:
        if abs(p) in repeated:
            continue
        ra, rb = root[abs(a)], root[abs(b)]
        count = int(ra in pinned) + int(rb in pinned)
        both += count == 2
        one += count == 1
        if not count and ra == rb:
            equal += (label[abs(a)] ^ (a < 0)) == (label[abs(b)] ^ (b < 0))
    return 4*repetitions+3*both+one+equal, (repetitions, both, one, equal)


def grouped_controls():
    rng = Random(96312)
    four = [(1, 2), (-1, 2), (1, -2), (-1, -2)]
    # The second template has a crossing edge with just one endpoint in a pinned island.
    templates = (four, four+[(2, 3)], [(1, 2), (2, 3), (1, 3), (-1, 3), (-2, -3)])
    prices = Counter()
    threshold_tests = quantiles = states = 0
    for trial in range(96):
        pairs = templates[trial % len(templates)]
        width = len(pairs)
        shared = 1 + trial % width
        shuffle = list(range(width))
        rng.shuffle(shuffle)
        pivots = list(range(1, width+1))
        right = [pivots[shuffle[i]] if i < shared else width+1+i-shared for i in range(width)]
        right = [p if rng.randrange(2) else -p for p in right]
        if trial % 7 == 0:
            right = list(map(abs, right))
        def side(names, offset):
            def shift(x):
                return (1 if x > 0 else -1)*(abs(x)+offset)
            return [(p, shift(a), shift(b)) for p, (a, b) in zip(names, pairs)]
        rows = side(pivots, 100) + side(right, 110)
        price, indicators = repeat_charge(rows)
        prices.update({i: v for i, v in enumerate(indicators)})
        prices["zero"] += price == 0
        demands, n = literal_masks(pairs)
        tau = 2*min(d.bit_count() for d in demands)
        names = sorted({abs(p) for p, _, _ in rows})
        index = {p: i for i, p in enumerate(names)}
        multiplicity = Counter(abs(p) for p, _, _ in rows)
        weights = [rng.randrange(1, 8) for _ in names]
        word_count = 1 << len(names)
        raw_weights, costs = [], []
        for z in range(word_count):
            raw_weights.append(prod(a if z >> i & 1 else 8-a for i, a in enumerate(weights)))
            active = sum(1 << j for j, (p, _, _) in enumerate(rows) if
                         (z >> index[abs(p)] & 1) == (p < 0))
            costs.append(sum(min(((active >> start) & d).bit_count() for d in demands)
                             for start in (0, width)))
        states += word_count
        for d in range(min(costs), tau+1):
            failure = [k > d for k in costs]
            essential = {p for p in names if any(failure[z] != failure[z ^ (1 << index[p])]
                                                   for z in range(word_count))}
            # The cheapest compatible selection takes the opposite sign on each inessential unique row.
            b = sum(multiplicity[p] == 1 for p in essential)
            assert 4*d >= 4*tau-b-price
            threshold_tests += 1
            mass = F(sum(w for w, k in zip(raw_weights, costs) if k <= d), 8**len(names))
            for lam in (F(3, 8), F(1, 2)):
                deficits = sum(max(F(), lam-F(weights[index[abs(p)]] if p < 0 else
                                               8-weights[index[abs(p)]], 8)) for p, _, _ in rows)
                gap = max(F(), lam*tau-deficits-d)
                max_side = max(Counter(p for p, _, _ in rows).values())
                assert tau == 0 or float(mass) <= 2**(2*n)*exp(-float(2*gap**2/(max_side*tau)))+1e-12
                quantiles += 1
    assert min(prices[i] for i in range(4)) > 0 and prices["zero"] > 0
    return states, threshold_tests, quantiles, dict(prices)


def margin_controls():
    n, eta, ln2 = 4000, F(1, 2**25), F(694, 1000)
    j = [equal_marks(h, n) for h in range(n+1)]
    half = F(1, 2)
    table = {}
    for lam, target in ((half, 114876), (F(9, 20), 106475), (F(2, 5), 95804),
                        (F(391, 1000), 93768)):
        bounds = []
        for h in range(n):
            p = F(h, n)
            error = upper_root(F(225, 2)*eta*ln2*(1-p))
            bounds.append(lam/4+(F(1, 8)-lam/4)*p-max(j[h:h+2])/8
                          -error-(18+F(81, 8))*eta)
        assert min(bounds) > F(target, 10**6), (lam, float(min(bounds)))
        table[str(lam)] = round(float(min(bounds)), 9)
    cutoff = F(3, 32)
    assert F(114876, 10**6)-cutoff > F(2112, 100000)
    tail = {}
    for lam, number in ((half, F(51999, 10**8)), (F(2, 5), F(2, 100000)),
                        (F(19, 50), F(57, 10**10))):
        gap = lam*(F(1, 4)-18*eta)-cutoff
        lower = F(8, 15)*gap**2-40*eta*ln2
        assert gap > 0 and lower > number
        tail[str(lam)] = float(lower)
    share = 1-cutoff/F(107, 1000)-18*eta/F(5, 1000)-40*eta*10000
    assert share > F(11, 100)
    assert 2*(F(245, 2000)-F(107, 1000))**2/F(15, 4)-ln2/10000 > F(1, 18000)
    edited = half*(F(1, 4)-18*eta)-cutoff-F(3, 100)
    assert F(8, 15)*edited**2-40*eta*ln2 > F(56, 10**10)
    return table, tail, float(share)


if __name__ == "__main__":
    print("Grouped raw boundaries, semantic thresholds, quantiles and signed repeat charges", grouped_controls())
    print("Rational budget, logarithmic acceptance and rare-row certificates", margin_controls())
