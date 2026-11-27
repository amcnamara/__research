"""Finite controls for the ordered-tuple flat encoding and a native pivot update."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, exp, sqrt


def parity_mask(word):
    mask = 0
    for site in word:
        mask ^= 1 << site
    return mask


def suffix_counts(n, depth):
    count = [[int(k == 0) for k in range(n + 1)]]
    for _ in range(depth):
        prev = count[-1]
        count.append([(k * prev[k-1] if k else 0)
                      + ((n-k)*prev[k+1] if k < n else 0)
                      for k in range(n+1)])
    return count


def encodings():
    suffixes = coefficients = 0
    for n, max_t in [(3, 7), (4, 6), (5, 4)]:
        counts = suffix_counts(n, max_t)
        for t in range(max_t+1):
            tuples = list(product(range(n), repeat=t))
            hist = Counter(map(parity_mask, tuples))
            assert all(hist[p] == counts[t][p.bit_count()] for p in range(1 << n))
            for word in tuples:
                p = parity_mask(word)
                residual = p
                probability = F(1)
                for h, site in enumerate(word):
                    prev = counts[t-h][residual.bit_count()]
                    residual ^= 1 << site
                    probability *= F(counts[t-h-1][residual.bit_count()], prev)
                assert residual == 0 and probability == 1/F(hist[p])
                suffixes += 1
            if t < n-1:
                continue
            labels = [p for p in hist]
            assert len(labels) == 1 << (n-1)
            size = len(labels)

            def character(mask, p):
                return (-1) ** ((mask & p).bit_count() % 2)

            # The Walsh rows evaluate using only the nonroot bits. Check
            # W's column Gram and W*V for the explicitly normalized tuple sums.
            for x in range(0, 1 << n, 2):
                for y in range(0, 1 << n, 2):
                    assert sum(character(x ^ y, p) for p in labels) == size*int(x == y)
                    direct = sum(character(x ^ y, parity_mask(word))
                                 / sqrt(size * hist[parity_mask(word)] * n**t) for word in tuples)
                    frame = sum(character(x ^ y, p)*sqrt(size*hist[p]/n**t)
                                for p in labels)/size
                    assert abs(direct-frame) < 1e-12
                    coefficients += 1
            for site in range(1, n):
                for word in tuples:
                    assert (-1) ** word.count(site) == character(1 << site, parity_mask(word))
    return suffixes, coefficients


def contractions():
    entries = 0
    for n, t in [(4, 2), (4, 3), (4, 5), (5, 5)]:
        count = suffix_counts(n, t)
        sectors = [p for p in range(1 << n) if count[t][p.bit_count()]]
        outputs = [q for q in range(1 << n) if count[t-2][q.bit_count()]]
        suffixes = list(product(range(n), repeat=t-2))
        for a, b in product((1, -1), repeat=2):
            # Actual normalized bra on ordered pairs (0,1) times (2,3).
            bra = {(0, 2): 1, (0, 3): -b, (1, 2): -a, (1, 3): a*b}
            direct = defaultdict(int)
            for suffix in suffixes:
                projected = Counter()
                for prefix, sign in bra.items():
                    projected[parity_mask(prefix + suffix)] += sign
                for p, v in projected.items():
                    for r, w in projected.items():
                        direct[p, r] += v*w
            for p in sectors:
                for r in sectors:
                    # Multiply both Gram matrices by 4 sqrt(C_t,p C_t,r)
                    # to compare integers independently of roundoff.
                    value = 0
                    for q in outputs:
                        left = sum(s for prefix, s in bra.items() if p ^ parity_mask(prefix) == q)
                        right = sum(s for prefix, s in bra.items() if r ^ parity_mask(prefix) == q)
                        value += count[t-2][q.bit_count()]*left*right
                    assert value == direct[p, r]
                    entries += 1
    return entries


def local_ratios():
    comparisons = multipliers = 0
    for n in (4, 5, 6, 9, 15):
        count = suffix_counts(n, 40*n + 2)
        for r in sorted({n, n+1, 2*n, 8*n, 25*n, 40*n}):
            bound = 1 + F((n-2)**2, r*(r-n+2))
            if r >= 8*n:
                k = r//(8*n)
                k -= int(k % 2 == 0)
                bound = min(bound, 1 + F(1, 8**k))
            for s in range(r % 2, n-1, 2):
                small, large = sorted((count[r][s], count[r][s+2]))
                assert large <= small * bound
                comparisons += 1
            for s in range(r % 2, n+1, 2):
                p = (1 << s) - 1
                for i, j in product(range(n), repeat=2):
                    q = p ^ (1 << i) ^ (1 << j)
                    squared = F(n*n*count[r][q.bit_count()], count[r+2][s])
                    assert 1 / bound**2 <= squared <= bound**2
                    multipliers += 1
    return comparisons, multipliers


def measurements():
    tested = 0
    for n in (4, 5, 8, 17, 32, 65):
        count = suffix_counts(n, 4*n)
        for t in (n-1, n, 2*n, 4*n):
            size = 1 << (n-1)
            denom = n**t
            distribution = [(k, F(count[t][k], denom)) for k in range(t % 2, n+1, 2)]
            assert sum(comb(n,k)*v for k,v in distribution) == 1
            mean = sum(comb(n,k)*v*(n-2*k) for k,v in distribution)
            second = sum(comb(n,k)*v*(n-2*k)**2 for k,v in distribution)
            assert mean == n * F(n-2, n)**t and second-mean**2 <= n
            chi = sum(comb(n,k)*(size*v-1)**2/size for k,v in distribution)
            # Representatives of complementary characters are exactly those sets
            # omitting the chosen root; pairs in this sum may exceed n/2.
            parseval = sum(comb(n-1,j)*F(n-2*j,n)**(2*t) for j in range(1,n))
            assert chi == parseval
            affinity = sum(comb(n,k)*sqrt(float(v)/size) for k,v in distribution)
            assert 2*(1-affinity) <= float(chi) + 1e-13
            assert affinity**2 <= 16*n / float(mean)**2 + 1e-13
            assert float(chi) <= (1+exp(-4*t/n))**n - 1 + 1e-11
            tested += 1
    return tested


def failed_cost(edges, word):
    values = defaultdict(lambda: [0, 0])
    for u, v, color, pole, sign in edges:
        values[color][pole] += ((word >> u) ^ (word >> v) ^ sign) & 1
    return sum(min(counts) for counts in values.values())


def gain_test(n, edges, pivots):
    groups = defaultdict(set)
    for u, v, color, _, _ in edges:
        groups[color].update((u, v))
    assert all(len(group.intersection(pivots)) <= 1 for group in groups.values())
    costs = [failed_cost(edges, x) for x in range(1 << n)]
    gains = {j: F(sum(abs(value-costs[x ^ (1 << j)]) for x, value in enumerate(costs)),
                  len(costs)) for j in pivots}
    base = F(sum(costs), len(costs))
    predicted = base - sum(gains.values())/2
    results = []
    for x in range(1 << n):
        chosen = x
        for j in pivots:
            zero = x & ~(1 << j)
            one = zero | (1 << j)
            chosen = (chosen & ~(1 << j)) | (int(costs[one] < costs[zero]) << j)
        best = min(costs[(x & ~sum(1 << j for j in pivots))
                         | sum(b << j for b, j in zip(bits, pivots))]
                   for bits in product(range(2), repeat=len(pivots)))
        assert costs[chosen] == best
        results.append(best)
    assert F(sum(results), len(results)) == predicted
    root = next(i for i in range(n) if i not in pivots)
    assert F(sum(v for x, v in enumerate(results) if not (x >> root) & 1), len(costs)//2) == predicted
    return base, predicted, gains


def forest_law(edges, pivot):
    counts = Counter((color, pole) for _, _, color, pole, _ in edges)
    amplitudes = {0: F(1)}
    for u, v, color, pole, _ in edges:
        if pivot not in (u, v):
            continue
        same = counts[color, pole]-1
        opposite = counts[color, 1-pole]
        pivotal = F(sum(comb(same, s)*comb(opposite, o) for s in range(same+1)
                        for o in range(s+1, opposite+1)), 1 << (same+opposite))
        new = defaultdict(F)
        for w, mass in amplitudes.items():
            for shift, prob in [(-1, pivotal/2), (0, 1-pivotal), (1, pivotal/2)]:
                new[w+shift] += mass*prob
        amplitudes = new
    return sum(abs(w)*p for w, p in amplitudes.items())


def pivots():
    first = [(0, 1, 0, 0, 1), (2, 3, 0, 1, 1)]
    base, final, gain = gain_test(4, first, (1,))
    assert base/2 == F(1, 8) and final == 0 and gain[1] == forest_law(first, 1)
    # Three independent colors incident to the pivot; their opposing edges
    # use separate right sites. Check all eight choices of edge signs.
    edges = [(0, 3*c+1, c, 0, 0) for c in range(3)]
    edges += [(3*c+2, 3*c+3, c, 1, c % 2) for c in range(3)]
    for signs in range(8):
        changed = [(u, v, c, p, s ^ ((signs >> c) & 1)) for u, v, c, p, s in edges]
        _, _, gain = gain_test(10, changed, (0,))
        assert gain[0] == forest_law(changed, 0)
    variable = first + [(4, 5, 0, 1, 0)]
    _, _, gain = gain_test(6, variable, (1,))
    assert gain[1] == forest_law(variable, 1)
    shared = first + [(0, 4, 1, 0, 0), (2, 5, 1, 1, 1)]
    # The two pivots see correlated surroundings, which is allowed in the mean.
    base, final, _ = gain_test(6, shared, (1, 4))
    assert base == F(1, 2) and final == 0
    return 11


if __name__ == "__main__":
    print("Ordered suffix probabilities and sign-frame coefficients:", *encodings())
    print("Exact compressed native matrix entries:", contractions())
    print("Parity ratio and contraction multiplier comparisons:", *local_ratios())
    print("Single-word measurement controls:", measurements())
    print("Native pivot-update systems:", pivots())
