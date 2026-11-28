"""Exact local envelope and sampled pairwise menus for positive triple laws."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import ceil, floor, lcm, prod
from random import Random


WORDS = range(8)
EVEN = (0, 3, 5, 6)
ODD = (1, 2, 4, 7)


def normalize(weights):
    total = sum(weights)
    return tuple(F(w, total) for w in weights)


def pair_products(values):
    return tuple(prod(values[w] for w in parity) for parity in (EVEN, ODD))


def orientation(p):
    even, odd = pair_products(p)
    if even >= odd:
        return EVEN, ODD, odd/even
    return ODD, EVEN, even/odd


def pairwise_weights(rng, hard=False):
    fields = [[rng.randint(1, 7) for _ in range(2)] for _ in range(3)]
    pairs = {edge: [rng.randint(1, 5) for _ in range(4)]
             for edge in combinations(range(3), 2)}
    if hard:
        pairs[0, 2][rng.randrange(4)] = 0
    weights = []
    for w in WORDS:
        bits = tuple((w >> i) & 1 for i in range(3))
        weights.append(prod(field[b] for field, b in zip(fields, bits)) *
                       prod(table[2*bits[i]+bits[j]] for (i, j), table in pairs.items()))
    return weights


def charts(p, noise):
    """Each entry is its envelope weight and its sublaw (unnormalized)."""
    favorable, _, t = orientation(p)
    if t == 1:
        return [(F(1), p)]
    low = (1-t) / ((1-noise)*(3-t*(noise+noise**2+noise**3)))
    high = 1 - noise*low
    assert low > 0 and high > 0
    result = []
    for a, weight in ((F(1), high/4), (noise, low/4)):
        for pivot in favorable:
            profile = [a]*8
            for w in favorable:
                profile[w] = t*a**4 if w == pivot else F(1)
            result.append((weight, tuple(weight*p[w]*profile[w] for w in WORDS)))
    return result


def dual_test(p, candidate):
    favorable, opposite, t = orientation(p)
    raw = [q / mass for q, mass in zip(candidate, p)]
    scale = max(raw)
    u = [value/scale for value in raw]
    assert prod(u[w] for w in favorable) == t*prod(u[w] for w in opposite)
    assert sum(u[w] for w in favorable) <= 3 + prod(u[w] for w in favorable)
    for w in opposite:
        assert sum(u[i] for i in favorable) <= 3 + t*u[w]


def local_controls(p, rng):
    favorable, opposite, t = orientation(p)
    optimum = (4-t)/3
    last = None
    count = duals = 0
    for noise in (F(1, 2), F(1, 8), F(1, 64), F(1, 512), F(0)):
        menu = charts(p, noise)
        envelope = sum(weight for weight, _ in menu)
        assert envelope == 1 + (1-t)/(3-t*(noise+noise**2+noise**3))
        assert optimum <= envelope < F(4, 3)
        if last is not None and t < 1:
            assert envelope < last
        last = envelope
        assert all(sum(q[w] for _, q in menu) == p[w] for w in WORDS)
        for weight, q in menu:
            assert weight == max(q[w]/p[w] for w in WORDS)
            even, odd = pair_products(q)
            assert even == odd
            dual_test(p, q)
            if noise or t == 1:
                assert min(q) > 0
            elif not all(q):
                support = [w for w in WORDS if q[w]]
                omitted, = set(favorable) - set(support)
                center = omitted ^ 7
                assert support == [w for w in WORDS if (w ^ center).bit_count() == 1]
            count += 1
        if not noise:
            assert envelope == optimum
            # The dual inequality is saturated by every nonzero summand.
            for weight, q in menu:
                for w in opposite:
                    assert sum(q[i]/p[i] for i in favorable) == 3*weight + t*q[w]/p[w]
    for hard in (False, True):
        for _ in range(5):
            dual_test(p, pairwise_weights(rng, hard))
            duals += 1
    return count, duals


def product_menu(tables, noises):
    menus = [charts(p, a) for p, a in zip(tables, noises)]
    envelope = prod(sum(w for w, _ in menu) for menu in menus)
    words = tuple(product(WORDS, repeat=len(tables)))
    target = tuple(prod(p[x] for p, x in zip(tables, word)) for word in words)
    items = []
    for labels in product(*menus):
        weight = prod(w for w, _ in labels)
        prob = weight / envelope
        ratios = tuple(prod(q[x] for (_, q), x in zip(labels, word))/(mass*prob)
                       for word, mass in zip(words, target))
        assert min(ratios) >= 0 and max(ratios) == envelope
        items.append((prob, ratios))
    assert sum(prob for prob, _ in items) == 1
    assert all(sum(prob*ratios[i] for prob, ratios in items) == 1 for i in range(len(words)))
    return target, items, envelope


def tensor_dual(tables):
    """Test the signed functional on product charts with correlated labels."""
    menus = [charts(p, F(0)) for p in tables]
    profiles = [[tuple(q[w]/(p[w]*weight) for w in WORDS)
                 for weight, q in menu] for p, menu in zip(tables, menus)]
    coefficients = []
    for p in tables:
        favorable, opposite, t = orientation(p)
        coefficient = [F(0)]*8
        for w in favorable:
            coefficient[w] = F(1, 3)
        coefficient[opposite[0]] = -t/3
        coefficients.append(coefficient)
    lower = prod(sum(row) for row in coefficients)
    joint = [[a*b for b, _ in menus[1]] for a, _ in menus[0]]
    # Two pivots have the same difference profile in the high and low groups
    # up to the high group's factor (1-t). Perturb just one column.
    t = orientation(tables[0])[2]
    change = min(row[0] for row in joint)/2
    for i, factor in ((0, 1), (1, -1), (4, t-1), (5, 1-t)):
        joint[i][0] += change*factor
    assert all(a > 0 for row in joint for a in row)
    assert joint[0][0]*joint[1][1] != joint[0][1]*joint[1][0]
    for x, y in product(WORDS, repeat=2):
        combined = sum(joint[i][j]*left[x]*right[y] for i, left in enumerate(profiles[0])
                       for j, right in enumerate(profiles[1]))
        assert combined == 1
    assert sum(sum(row) for row in joint) == lower

    # Include singleton profiles with a negative local functional.
    for p, family in zip(tables, profiles):
        opposite = orientation(p)[1]
        family.append(tuple(F(w == opposite[0]) for w in WORDS))
    count = negative = 0
    for left, right in product(*profiles):
        direct = sum(coefficients[0][x]*coefficients[1][y]*left[x]*right[y]
                     for x, y in product(WORDS, repeat=2))
        factored = prod(sum(a*b for a, b in zip(values, coeff))
                        for values, coeff in zip((left, right), coefficients))
        assert direct == factored and abs(direct) <= max(left)*max(right)
        negative += direct < 0
        count += 1
    assert negative > 0
    return count


def two_draws(tables):
    """Exhaust the actual importance law, including the random normalizer."""
    target, items, _ = product_menu(tables, (F(1, 4), F(1, 8)))
    normalizers = [sum(p*y for p, y in zip(target, ratios)) for _, ratios in items]
    assert min(normalizers) < 1 < max(normalizers)
    probability = good = F(0)
    count = good_count = 0
    for i, j in combinations_with_replacement(range(len(items)), 2):
        pi, ri = items[i]
        pj, rj = items[j]
        prob = pi*pj*(1 if i == j else 2)
        probability += prob
        count += 1
        ratios = [(x+y)/2 for x, y in zip(ri, rj)]
        if min(ratios) < F(1, 2) or max(ratios) > F(3, 2):
            continue
        z = (normalizers[i]+normalizers[j])/2
        assert F(1, 2) <= z <= F(3, 2) and min(ratios)/z >= F(1, 3)
        if good_count == 0:
            proposal = [p*y/z for p, y in zip(target, ratios)]
            assert sum(proposal) == 1
            assert 1 <= sum(p*p/q for p, q in zip(target, proposal)) <= 3
        good_count += 1
        good += prob
    assert probability == 1 and 0 < good < 1
    return count, good_count


def repeated_tail(outcomes, envelope, draws):
    """Use integer convolution for the exact tail of an importance average."""
    steps = lcm(*(x.denominator for x in outcomes))
    denominator = lcm(*(p.denominator for p in outcomes.values()))
    kernel = [(int(x*steps), int(p*denominator)) for x, p in outcomes.items()]
    counts = [1]
    for _ in range(draws):
        new = [0]*(len(counts)+max(j for j, _ in kernel))
        for j, weight in kernel:
            for i, count in enumerate(counts):
                new[i+j] += count*weight
        counts = new
    assert sum(counts) == denominator**draws
    # The convolution tracks Y / envelope for Y of mean one.
    total = draws*steps
    bad = sum(count for i, count in enumerate(counts)
              if abs(2*i*envelope - 2*total) > total)
    return F(bad, denominator**draws)


def concentration(tables):
    _, items, envelope = product_menu(tables, (F(0), F(0)))
    distributions = Counter()
    for i in range(64):
        outcomes = Counter()
        for prob, ratios in items:
            outcomes[ratios[i]/envelope] += prob
        distributions[tuple(sorted(outcomes.items()))] += 1
    assert len(distributions) == 4
    draws = 192
    exponent = F(draws, 12)/envelope
    union_bound = F(0)
    for distribution, multiplicity in distributions.items():
        tail = repeated_tail(dict(distribution), envelope, draws)
        # 2^-ceil(2x) <= exp(-x) <= 2^-floor(x) since 1/2 < log(2) < 1.
        assert 0 < tail <= F(2, 2**ceil(2*exponent))
        union_bound += multiplicity*tail
    assert union_bound <= F(128, 2**floor(exponent)) < 1
    return len(distributions), draws


def main():
    rng = Random(81643)
    tables = []
    for i in range(32):
        weights = pairwise_weights(rng)
        weights[i % 8] *= (F(1), F(3, 2), F(5), F(101, 99))[i % 4]
        tables.append(normalize(weights))
    assert {orientation(p)[0] for p in tables} == {EVEN, ODD}
    chart_count = dual_count = 0
    for p in tables:
        n, m = local_controls(p, rng)
        chart_count += n
        dual_count += m
    # Heterogeneous rational contrast ratios keep all powers in a small lattice.
    first, second = pairwise_weights(rng), pairwise_weights(rng)
    first[0] *= 2
    second[1] *= F(3, 2)
    pair = (normalize(first), normalize(second))
    assert tuple(orientation(p)[2] for p in pair) == (F(1, 2), F(2, 3))
    tensor_count = tensor_dual(pair)
    histograms, good = two_draws(pair)
    tails, draws = concentration(pair)
    print(f"Verified {chart_count:,} charts on {len(tables)} triples, including exact optimal "
          f"envelopes and positive approximants, plus {dual_count} independent dual tests.")
    print(f"Enumerated {histograms:,} two-draw menus. {good:,} satisfied the uniform "
          "half-relative-error test and the normalized moment bound.")
    print(f"Checked {tensor_count} signed product functionals and an optimal "
          "correlated decomposition on 64 words.")
    print(f"Exact {draws}-draw convolution certified every one of 64 words across "
          f"{tails} distinct importance distributions.")


if __name__ == "__main__":
    main()
