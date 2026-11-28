"""Exact controls for choosing NAE pairs from Boolean-valid Gram matrices."""

from collections import Counter
from fractions import Fraction
from math import asin, pi, sqrt
from itertools import combinations, product


LENGTH = 7
COPIES = 12
SIGNS = (-1, 1)


def minimum_pair_passes(signs, correlations):
    cutoff = min(correlations)
    return any(value == cutoff and signs[i] != signs[j]
               for value, (i, j) in zip(correlations, ((0, 1), (0, 2), (1, 2))))


def check_repair_grid(scale=12):
    # A helper with evaluated first-pair correlation -b has two free entries.
    possible = range(-scale, scale + 1)
    helper_ok = {}
    for b in possible:
        helper_tables = [(-b, x, -scale + b - x)
                         for x in possible if -scale + b - x in possible]
        for core, label in product(SIGNS, repeat=2):
            helper_ok[b, core, label] = all(
                any(minimum_pair_passes((core, -label, leaf), table) for leaf in SIGNS)
                for table in helper_tables)
    checked = 0
    for a, b in product(possible, repeat=2):
        c = -scale - a - b
        if c not in possible:
            continue
        for left, right in product(SIGNS, repeat=2):
            if 3 * a < -scale and left == right:
                continue
            assert any(
                minimum_pair_passes((left, right, label), (a, b, c))
                and helper_ok[b, left, label] and helper_ok[c, right, label]
                for label in SIGNS)
            checked += 1
    return checked


def check_boolean_comparison():
    pairs = tuple(combinations(range(2 * LENGTH), 2))
    totals = Counter()
    sample_count = 0
    for edge_labels in product(SIGNS, repeat=LENGTH):
        for distinguished, z in enumerate(edge_labels):
            core = [0] * LENGTH
            core[distinguished] = -z
            for d in range(1, LENGTH):
                i = (distinguished + d) % LENGTH
                core[i] = -core[(i - 1) % LENGTH] if d > 1 else -z
            assert sum(core[i] == core[(i+1) % LENGTH] for i in range(LENGTH)) == 1
            assert all(len({core[i], core[(i+1) % LENGTH], edge_labels[i]}) > 1
                       for i in range(LENGTH))
            word = tuple(core) + edge_labels
            for i, j in pairs:
                totals[i,j] += word[i] * word[j]
            sample_count += 1
    gram = {e: Fraction(v, sample_count) for e, v in totals.items()}
    within_core = [(i, j) for i, j in pairs if j < LENGTH]
    incidences = [(i, j) for i, j in pairs if i < LENGTH <= j]
    between_labels = [(i, j) for i, j in pairs if i >= LENGTH]
    for i, j in within_core:
        d = min(j-i, LENGTH-(j-i))
        assert gram[i,j] == (-1)**d * (1 - Fraction(2*d, LENGTH))
    assert sum(gram[e]**2 for e in within_core) == 5
    assert all(abs(gram[e]) == Fraction(1, LENGTH) for e in incidences)
    assert all(gram[e] == 0 for e in between_labels)
    assert sum(gram[e]**2 for e in incidences) * COPIES == 12
    budget = Fraction(17, 168)
    assert 9 * budget < Fraction(955, 1000)**2  # margin above 0.045.
    return sample_count


def necklace(k):
    rows = []
    for block in range(k):
        for edge in range(LENGTH):
            left = ('v', block, edge)
            right = ('v', block, (edge+1) % LENGTH)
            labels = [('z', block, edge, j) for j in range(COPIES)]
            rows.append(((1, left), (1, right), (1, labels[0])))
            for j in range(COPIES-1):
                if j < 2:
                    helper = ('h', (block + j - 1) % k)
                else:
                    helper = ('t', block, edge, j)
                for sign in SIGNS:
                    rows.append(((1, labels[j]), (-1, labels[j+1]), (sign, helper)))
    return rows


def check_necklace():
    k = 3
    rows = necklace(k)
    counts = Counter(site for row in rows for _, site in row)
    assert max(counts.values()) == 28 and len(rows) == 161*k
    assert all(len({site for _, site in row}) == 3 for row in rows)
    # Check one reflection and one rotation of the core cycle in a single
    # block, plus rotation of the whole necklace, on the actual signed rows.
    def multiset(transform):
        return Counter(tuple(sorted((sign, transform(site)) for sign, site in row))
                       for row in rows)
    identity = multiset(lambda site: site)
    for step, offset in ((1,1), (-1,0)):
        def permute(site):
            kind, block, *indices = site
            if block != 0 or kind == 'h':
                return site
            i, *suffix = indices
            # Edge i is the unordered link between i and i+1.
            j = step * i + offset - int(step == -1 and kind != 'v')
            return (kind, block, j % LENGTH, *suffix)
        assert multiset(permute) == identity
    assert multiset(lambda s: (s[0], (s[1]+1) % k, *s[2:])) == identity
    # Distinct edge differences on a uniform path are jointly uniform.
    differences = Counter(tuple(a != b for a, b in zip(x, x[1:]))
                          for x in product(SIGNS, repeat=COPIES))
    assert len(differences) == 2**(COPIES-1) and set(differences.values()) == {2}
    assert Fraction(161, 8) < Fraction(77, 2)
    return len(rows)



def check_direct_rounding():
    triple_law = tuple(x for x in product(SIGNS, repeat=3) if len(set(x)) == 2)
    k = 3
    sums = Counter()
    samples = 0
    for triangles in product(triple_law, repeat=k):
        for shared in SIGNS:
            word = sum(triangles, ()) + (shared,) * k
            for i in range(k):
                h, next_h = word[3*k+i], word[3*k+(i+1) % k]
                raw = triangles[i][0]
                assert all(len({h, -next_h, t * raw}) > 1 for t in SIGNS)
            for i, j in combinations(range(len(word)), 2):
                sums[i,j] += word[i] * word[j]
            samples += 1
    for (i, j), total in sums.items():
        expected = 1 if i >= 3*k else Fraction(-1, 3) if i//3 == j//3 else 0
        assert Fraction(total, samples) == expected
    q = -0.5 + 3 * asin(1/sqrt(3)) / pi
    sharp_checks = 0
    denominator = 64
    for a in range(denominator+1):
        for b in range(denominator+1-a):
            pvals = (a/denominator, b/denominator, (denominator-a-b)/denominator)
            direct = -0.5 + sum(asin(sqrt(x)) for x in pvals)/pi
            assert direct <= q + 1e-12
            sharp_checks += 1
    # q > 1/16 exactly since sin(pi/8) > 1/3.
    assert Fraction(14, 9)**2 > 2
    assert 4 + Fraction(17, 32) - Fraction(95, 16) < -1
    assert len(triple_law) == 6
    return samples, sharp_checks, q


if __name__ == '__main__':
    print(f'{check_repair_grid()} local extension tests passed on the rational grid.')
    print(f'{check_boolean_comparison()} actual satisfying draws reproduce the cost 17.')
    print(f'{check_necklace()} printed clauses passed the three symmetry tests.')
    draws, grid, q = check_direct_rounding()
    print(f"{draws} genuine full words and {grid} clause probabilities checked; maximum {q:.9f}.")
