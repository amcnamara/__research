"""Exact native fillings, mixed replica prefix queries and affine word extraction."""

from collections import defaultdict
from fractions import Fraction as Q
from random import Random

from odd_characteristic_equations_on_a_free_mask import multiply
from finding_boundary_periods_by_doubling_native_spin_regions import passing


def bit(word, site):
    return (word >> site) & 1


def chi(word, mask):
    return -1 if (word & mask).bit_count() % 2 else 1


def solve(matrix, rhs):
    """One rational solution, with free coordinates zero."""
    rows = [list(map(Q, row)) + [Q(value)] for row, value in zip(matrix, rhs)]
    pivots = []
    for j in range(len(matrix[0])):
        p = next((p for p in range(len(pivots), len(rows)) if rows[p][j]), None)
        if p is None:
            continue
        i = len(pivots)
        rows[p], rows[i] = rows[i], rows[p]
        rows[i] = [x / rows[i][j] for x in rows[i]]
        for k, row in enumerate(rows):
            if k != i and row[j]:
                rows[k] = [x-row[j]*y for x, y in zip(row, rows[i])]
        pivots.append(j)
    assert all(not any(row) for row in rows[len(pivots):])
    out = [Q(0)]*len(matrix[0])
    for i, j in enumerate(pivots):
        out[j] = rows[i][-1]
    return out


def fit(features):
    dim = len(features[0])
    first = [sum(row[j] for row in features) for j in range(dim)]
    grams = [[sum(row[j]*row[k] for row in features) for k in range(dim)]
             for j in range(dim)]
    return solve(grams, first)


def score(row, coeff):
    return sum(x*y for x, y in zip(row, coeff))


def native(chain, signing):
    public = 3+chain
    edges = [(0 if j == 0 else j+2, j+3, public+j) for j in range(chain)]
    rows = [((0, 1, 2), signing), *((sites, 0) for sites in edges)]
    features, minimum, lifts = [], [], []
    for boundary in range(1 << public):
        amounts = [0]*(chain+1)
        best, best_word = len(rows)+1, None
        for private in range(1 << chain):
            word = boundary | (private << public)
            loss = sum(not passing(word, row) for row in rows)
            if loss < best:
                best, best_word = loss, word
            if loss == 0:
                amounts[0] += 1
                first = next((j for j, (x, _, z) in enumerate(edges)
                              if bit(word, x) == bit(word, z)), None)
                if first is not None:
                    amounts[first+1] += 1
        features.append(amounts)
        minimum.append(best)
        lifts.append(best_word)
    return (features, minimum, lifts, rows)


def normalized_walsh(values):
    coeffs = list(map(Q, values))
    step = 1
    while step < len(coeffs):
        for start in range(0, len(coeffs), 2*step):
            for j in range(start, start+step):
                a, b = coeffs[j], coeffs[j+step]
                coeffs[j], coeffs[j+step] = a+b, a-b
        step *= 2
    return {s: c/len(values) for s, c in enumerate(coeffs) if c}


def mixed_prefix(features, coeff, depth, prefix):
    # Summing both replicas with the surviving equality bridges factors by their
    # free suffix. The fixed frequency contributes its character on both shores.
    by_suffix = defaultdict(lambda: [0]*len(coeff))
    for b, row in enumerate(features):
        totals = by_suffix[b >> depth]
        sign = chi(b, prefix)
        for j, value in enumerate(row):
            totals[j] += sign*value
    return (len(features) >> depth)*sum(score(v, coeff)**2 for v in by_suffix.values())


def retrieve(features, coeff, cap):
    depth_limit = (len(features)-1).bit_length()
    live = [0] if mixed_prefix(features, coeff, 0, 0) else []
    for depth in range(depth_limit):
        live = [p | value << depth for p in live for value in (0, 1)
                if mixed_prefix(features, coeff, depth+1, p | value << depth)]
        if len(live) > cap:
            return None
    return {p: sum(chi(b, p)*score(row, coeff) for b, row in enumerate(features))/len(features)
            for p in live}


def check_replica(features, coeff, rng):
    # This enumeration keeps the two boundary assignments independent and
    # multiplies the actual bridge factors, including zeros and negative signs.
    n = (len(features)-1).bit_length()
    for _ in range(4):
        depth = rng.randrange(n+1)
        prefix = rng.randrange(1 << depth)
        input_scores = [score(row, coeff) for row in features]
        direct = 0
        for b, first in enumerate(input_scores):
            for b2, second in enumerate(input_scores):
                factors = 1
                for j in range(n):
                    s = chi(b ^ b2, 1 << j)
                    if j < depth:
                        factors *= s if bit(prefix, j) else 1
                    else:
                        factors *= 1+s
                direct += first*second*factors
        assert direct == mixed_prefix(features, coeff, depth, prefix)


def regional_controls(rng):
    checks = 0
    for k in range(6):
        for signing in range(4):
            features, minimum, _, _ = native(k, signing)
            n = len(features)
            coeff = fit(features)
            assert coeff == [1]+[-1]*k
            y = [score(row, coeff) for row in features]
            assert all(v == 1-loss for v, loss in zip(y, minimum))
            raw = [row[0] for row in features]
            assert Q(sum(raw)**2, n*sum(x*x for x in raw)) == Q(3, 4)*Q(9, 10)**k
            assert len(normalized_walsh(raw)) == 4*(1 << k)
            sparse = retrieve(features, coeff, 4)
            assert sparse == normalized_walsh(y) and len(sparse) == 4
            assert retrieve(features, coeff, 3) is None
            if k == 1:
                check_replica(features, coeff, rng)
                check_replica(features, [Q(2, 5), Q(-3, 7)], rng)
            checks += n
    # A stationary real projection need not be Boolean.
    f = [row[:1] for row in native(3, 0)[0]]
    c = fit(f)
    values = [score(row, c) for row in f]
    assert sum(x*(x-1) for x in values) == 0 and any(x > 1 for x in values)
    return checks


def pin(flat, j, label):
    base, dirs = flat
    pivot = next((p for p in dirs if bit(p, j)), None)
    if pivot is None:
        return flat if bit(base, j) == label else None
    return (base if bit(base, j) == label else base ^ pivot,
            [p ^ pivot if bit(p, j) else p for p in dirs if p != pivot])


def mean_character(flat, mask):
    base, dirs = flat
    return 0 if any(chi(d, mask) < 0 for d in dirs) else chi(base, mask)


def wordset(flat):
    base, dirs = flat
    words = [base]
    for d in dirs:
        words.extend(w ^ d for w in words[:])
    return words


def restrict(word, sites):
    return sum(bit(word, site) << j for j, site in enumerate(sites))


def term_controls(rng):
    # Seven independent source bits, and three early-read correlated copies of
    # independent pair differences. Pinning just those copies creates three new
    # constraints on the full original marginal with no individually fixed site.
    n = 10
    base = rng.randrange(1 << n)
    dirs = [(1 << j) | (1 << (7+j//2) if j < 6 else 0) for j in range(7)]
    initial = base, dirs
    all_words = wordset(initial)
    frozen = initial
    for j in range(7, 10):
        frozen = pin(frozen, j, bit(base, j))
    projections = {w & 127 for w in wordset(frozen)}
    assert len(projections) == 16 and all({bit(w, j) for w in projections} == {0, 1}
                                          for j in range(7))
    results = []
    for real in (True, False):
        terms = defaultdict(Q)
        direct = dict.fromkeys(all_words, Q(0))
        regions = []
        for i in range(7):
            sites = list(range(7)) if i == 0 else rng.sample(range(n), 7)
            features, minimum, lifts, rows = native(4, rng.randrange(8))
            f = [row[:1] for row in features] if real else features
            coeff = fit(f)
            ys = retrieve(f, coeff, len(f))
            majorant = defaultdict(Q, {0: Q(1)})
            for a, x in ys.items():
                majorant[a] -= (2 if real else 1)*x
                if real:
                    for b, y in ys.items():
                        majorant[a ^ b] += x*y
            for mask, value in majorant.items():
                global_mask = sum(1 << j for k, j in enumerate(sites) if bit(mask, k))
                terms[global_mask] += value
            for w in direct:
                local = restrict(w, sites)
                y = score(f[local], coeff)
                h = (1-y)**2 if real else 1-y
                assert h >= minimum[local]
                direct[w] += h
            regions.append((sites, lifts, rows))
        flat, prefix_means = initial, 0
        start = sum(direct.values())/len(direct)
        for j in [7, 8, 9, 0, 2, 4, 6, 1, 3, 5]:
            choices = []
            for label in (0, 1):
                child = pin(flat, j, label)
                if child is None:
                    continue
                estimate = sum(weight*mean_character(child, mask) for mask, weight in terms.items())
                members = wordset(child)
                assert estimate == sum(direct[w] for w in members)/len(members)
                choices.append((estimate, label, child))
                prefix_means += 1
            _, _, flat = min(choices)
        word, dirs_left = flat
        assert not dirs_left
        loss = 0
        for sites, lifts, rows in regions:
            b = restrict(word, sites)
            joined = lifts[b]
            assert joined % (1 << len(sites)) == b
            loss += sum(not passing(joined, row) for row in rows)
        assert loss <= direct[word] <= start
        results.append((prefix_means, loss))
    return results


def hash_panels(r, polynomial):
    size = 1 << (polynomial.bit_length()-1)
    for z in range(size):
        powers = [1]
        for _ in range(r-1):
            powers.append(multiply(powers[-1], z, polynomial))
        yield [sum((1 << j) for j, value in enumerate(powers) if chi(value, u) < 0)
               for u in range(size)]


def list_controls(rng):
    r = 9
    # Each signed wide core rejects an affine subspace on its shared sites.
    # Include constants and nontrivial gauge shifts. The first core has all
    # 256 allowed frequencies, while its total absolute Walsh mass is one.
    cores = [(list(range(r)), 0)]
    cores += [(rng.sample(range(r), w), rng.randrange(1 << w)) for w in (3, 4, 5, 6)]
    loss = [sum((restrict(x, sites) ^ twist) in (0, (1 << len(sites))-1)
                for sites, twist in cores) for x in range(1 << r)]
    flat_coeff = normalized_walsh([int(x in (0, (1 << r)-1)) for x in range(1 << r)])
    assert len(flat_coeff) == 256 and sum(map(abs, flat_coeff.values())) == 1
    coeff = normalized_walsh(loss)
    positive = sum(v for u, v in coeff.items() if u and v > 0)
    assert positive <= len(cores)
    tested = 0
    for modulus in (0b1011, 0b10011, 0b100101):
        panels = list(hash_panels(r, modulus))
        q = len(panels)
        actual = [Q(sum(loss[x] for x in xs), q) for xs in panels]
        predicted = [sum(v for u, v in coeff.items() if all(chi(x, u) == 1 for x in xs))
                     for xs in panels]
        upper = coeff[0]+Q(r-1, q)*positive
        assert actual == predicted and min(loss[x] for xs in panels for x in xs) <= min(actual)
        assert sum(actual)/q <= upper
        tested += q*q

    # Arbitrary negative spectrum with just three positive modes of unrestricted
    # size. Ignore the few remaining small positive coefficients as a tail.
    adverse = {u: -Q(1 + u % 7, 13) for u in range(1, 1 << r)}
    for u in (15, 96, 227):
        adverse[u] = Q(99)
    for u in (3, 9, 41, 97):
        adverse[u] = Q(1, 43)
    adverse[0] = Q(8)
    vals = [sum(weight*chi(x, u) for u, weight in adverse.items()) for x in range(1 << r)]
    panels = list(hash_panels(r, 0b100101))
    means = [Q(sum(vals[x] for x in panel), len(panel)) for panel in panels]
    assert len(panels) > (r-1)*3 and min(means) <= adverse[0]+Q(4, 43)
    # Adversarial native wide cores, one forbidden complementary pair per
    # tested pattern. Global consistency and every optimizing trace remain easy.
    selected = {x for xs in hash_panels(r, 0b1011) for x in xs}
    all_ones = (1 << r)-1
    representatives = {min(x, x ^ all_ones) for x in selected}
    actual = [sum((x ^ twist) in (0, all_ones) for twist in representatives)
              for x in range(1 << r)]
    assert sum(actual) == 2*len(representatives) < len(actual)
    assert all(actual[x] == 1 for x in selected)
    remaining = list(range(1 << r))
    for j in range(r):
        children = [[x for x in remaining if bit(x, j) == b] for b in (0, 1)]
        remaining = min(children, key=lambda words: sum(actual[x] for x in words))
    assert actual[remaining[0]] == 0
    return tested+sum(map(len, panels))


if __name__ == '__main__':
    rng = Random(78213)
    words = regional_controls(rng)
    extracts = [term_controls(rng) for _ in range(4)]
    print(f'{words} native boundary cases; 32 direct mixed-bridge checks')
    print(f'{sum(x[0] for pair in extracts for x in pair)} exact affine branch means; '
          f'{2*len(extracts)} stitched native words; '
          f'losses {[x[1] for pair in extracts for x in pair]}')
    print(f'{list_controls(rng)} deterministic hash-panel seed evaluations')
