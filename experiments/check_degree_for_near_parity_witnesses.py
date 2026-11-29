"""Check free one-color witnesses, matching distances and rational degree thresholds."""

from collections import Counter
from fractions import Fraction as F
from functools import reduce
from itertools import combinations, product
from math import prod
from operator import or_

from check_sat_loss_at_five_row_junctions import literal_masks, loss
from high_girth_near_parity_gap import pattern


ODD = (1, 2, 4, 7)
MARKED = (3, 5, 6)
BASE = F(3, 4)


def row_mask(scope):
    return sum(1 << v for v in scope)


def failure_tables(scopes):
    """Store the 64-word truth table of each actual signed OR clause as an integer."""
    tables = []
    for scope in scopes:
        table = {}
        for corner in ODD + MARKED:
            row = tuple(-(v+1) if (corner >> j) & 1 else v+1 for j, v in enumerate(scope))
            native = literal_masks([row])
            forbidden = sum(loss(native, word) << word for word in range(64))
            assert forbidden == sum((pattern(word, scope) == corner) << word for word in range(64))
            table[corner] = forbidden
        tables.append(table)
    return tables


def distances(scopes, marked, d, full_cube):
    rows = [row_mask(s) for s in scopes]
    colors = (3, 12, 48)
    gauges = [0] + [left | right for left, right in combinations(colors, 2)]
    errors = []
    for word in range(64):
        odd = sum(((row & word).bit_count() % 2) << i for i, row in enumerate(rows))
        defect = (odd ^ marked).bit_count()
        dist = min((word ^ gauge).bit_count() for gauge in gauges)
        assert (odd & marked).bit_count() <= dist
        assert odd.bit_count() <= d*dist
        assert marked.bit_count()+odd.bit_count()-2*dist <= defect <= marked.bit_count()+d*dist
        for gauge in gauges:
            centered = word ^ gauge
            if centered.bit_count() == dist:
                touches = sum(bool(row & centered) for row in rows)
                collisions = d*dist-touches
                assert odd.bit_count() >= d*dist-2*collisions
        if full_cube:
            assert 36*odd.bit_count() >= 7*d*dist
        # An odd word accepts three choices from the four unmarked corners, which include 111.
        sat_probability = F(1)
        marked_nonzero_even = 0
        for i, scope in enumerate(scopes):
            v = pattern(word, scope)
            corners = MARKED if marked >> i & 1 else ODD
            sat_probability *= F(sum(v != c for c in corners), len(corners))
            marked_nonzero_even += bool(marked >> i & 1) and v in MARKED
        assert sat_probability == BASE ** (odd & ~marked).bit_count() * F(2, 3)**marked_nonzero_even
        errors.append(defect)
    return errors


def matching_controls(scopes, tables, marked, d):
    rows = [row_mask(s) for s in scopes]
    incidence = [sum(bool(marked >> j & 1 and row >> v & 1) for j, row in enumerate(rows))
                 for v in range(6)]
    assert max(incidence) <= 1
    errors = distances(scopes, marked, d, d == 4)
    k = marked.bit_count()
    color_words = [(1 << i, 2 << i, 3 << i) for i in (0, 2, 4)]
    hist = [[0]*4 for _ in color_words]
    for left, right, both in color_words:
        for word in (0, left, right, both):
            assert errors[word] == k+sum(d-2*e for v, e in enumerate(incidence) if word >> v & 1)
    menus = [tuple(tab[c] for c in (MARKED if marked >> i & 1 else ODD))
             for i, tab in enumerate(tables)]
    signings = prod(map(len, menus))
    for choices in product(*menus):
        failed = reduce(or_, choices)
        assert not failed & 1  # The planted zero word always passes.
        for counts, (left, right, both) in zip(hist, color_words):
            free_left = not (failed >> left & 1)
            free_right = not (failed >> right & 1)
            assert (not (failed >> both & 1)) == (free_left and free_right)
            counts[free_left + 2*free_right] += 1
    for c, counts in enumerate(hist):
        probs = [BASE**(d-incidence[v]) for v in (2*c, 2*c+1)]
        for s in range(4):
            prior = prod(p if s >> j & 1 else 1-p for j, p in enumerate(probs))
            assert F(counts[s], signings) == prior
        mean = sum(F(counts[s]*errors[s << (2*c)], signings) for s in range(4)) / len(rows)
        assert mean == BASE**d + F(k, len(rows))*(1 + BASE**d*F(d-8, 3))
    return signings


def clause_controls():
    cube = list(product(range(2), range(2, 4), range(4, 6)))
    latin = [s for s in cube if sum(s) % 2 == 0]
    two_matchings = [s for s in cube if s[1]-2 == s[2]-4]
    stats = Counter()
    for scopes in (latin, two_matchings, cube):
        d = len(scopes)//2
        tables = failure_tables(scopes)
        assert all(sum(v in row for row in scopes) == d for v in range(6))
        for k in (0, 1, 2):
            for selected in combinations(range(len(scopes)), k):
                if len({v for i in selected for v in scopes[i]}) != 3*k:
                    continue
                marked = sum(1 << i for i in selected)
                stats['signings'] += matching_controls(scopes, tables, marked, d)
                stats['matchings'] += 1
                stats['signed_word_bounds'] += 64
    return stats


def collision_controls():
    """Expose distinct row slots within each color of a uniformly permuted layer."""
    n = 6
    masks = [s for s in range(1 << n) if s.bit_count() <= n//2]
    counts = 0
    for classes in product(masks, repeat=3):
        occupied = reduce(or_, classes)
        placed = sum(s.bit_count() for s in classes)
        i = placed+1
        if i > n//2:
            continue
        for current in classes:
            slots = [j for j in range(n) if not (current >> j & 1)]
            collisions = sum((occupied >> j) & 1 for j in slots)
            assert collisions == (occupied & ~current).bit_count()
            assert F(collisions, len(slots)) <= F(2*i, n)
            counts += 1
    return counts


def smallest_multiple(test):
    d = 24
    while not test(d):
        d += 24
    return d


def cubed_large_union(prefactor, d):
    # The exponent of the cubed probability is integral at every d=24b.
    assert d % 24 == 0
    return prefactor**3 * BASE**(14*(d//24)-3) <= F(1, 8)


def degree_thresholds():
    assert cubed_large_union(2304*480**2, 480)
    assert BASE**19 * 36 < 1
    answers = []
    for a in (4, 16, 64, 128, 256, 512):
        eps = F(1, 1 << a)
        necessary = smallest_multiple(lambda d: BASE**d <= eps)
        coarse = smallest_multiple(lambda d: cubed_large_union(18/eps, d))
        refined = smallest_multiple(lambda d: (18/eps)*BASE**(d-5) <= F(1, 2)
                                    and cubed_large_union(2304*d*d, d))
        assert necessary <= min(coarse, refined)
        assert refined <= max(480, necessary+24)
        answers.append((a, necessary, coarse, refined))
    return answers


if __name__ == '__main__':
    print('Exact free-mask histograms and signed distances', dict(clause_controls()), flush=True)
    print('Conditional permuted-layer collision bounds', collision_controls())
    print('Dyadic exponent, necessary and two sufficient degree multiples', degree_thresholds())
