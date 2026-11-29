"""Finite controls for the unrestricted width of a signed projective-line reprint."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb
from random import Random

from check_reprinting_ordinary_loss_at_binary_rank import profile
from equality_sign_queries import rank
from projective_line_native_profiles import ProjectiveLines, recognize_quartets
from reprinting_ordinary_loss_at_binary_rank import _compact_rows
from winding_at_signed_five_row_junctions import thermal_table


def all_functionals():
    results = []
    for s in (3, 4):
        g = ProjectiveLines(s)
        affine_free = [i for i in range(1, g.order) if i & (i - 1)]
        degree = g.points // 2
        stars = set(g.stars[1:])
        weights = Counter()
        for bits in range(1 << len(affine_free)):
            word = sum(((bits >> j) & 1) << (a - 1) for j, a in enumerate(affine_free))
            image = g.syndrome(word)
            support = word ^ g.linear[g.nearest(word)]
            size = support.bit_count()
            inside = sum(all(support >> (v - 1) & 1 for v in line) for line in g.lines)
            assert image.bit_count() == size * degree - 2 * comb(size, 2) + 4 * inside
            assert g.order * size <= 6 * image.bit_count()
            if image:
                assert image.bit_count() >= degree
                if image not in stars:
                    assert image.bit_count() >= 2 * degree - 2
            weights[image.bit_count()] += 1
        assert weights[degree] == g.points and weights[0] == 1
        assert rank(g.stars) == g.points - s
        results.append((s, sum(weights.values()), sorted(weights.items())))
    return results


def exhaustive_fano_reprints():
    g = ProjectiveLines(3)
    columns = sorted({g.syndrome(w) for w in range(1 << 7)} - {0})
    minima = [7, 7]
    witnesses = [None, None]
    seen = 0
    for k in range(4, 7):
        for selection in combinations_with_replacement(columns, k):
            seen += 1
            line_weights = [sum(col >> i & 1 for col in selection) for i in range(7)]
            if max(line_weights) > 3 or min(line_weights) < 2 or rank(selection) != 4:
                continue
            for j, minimum in enumerate((2, 3)):
                if min(line_weights) >= minimum and k < minima[j]:
                    minima[j], witnesses[j] = k, selection
    assert minima == [5, 6]
    signs = 0b0110101
    raw = g.raw_rows(signs)
    source = {g.syndrome(x): x for x in range(1 << 7)}
    comparisons = 0
    for j, selection in enumerate(witnesses):
        rows = []
        for i in range(7):
            scope = [site for site, col in enumerate(selection, 1) if col >> i & 1]
            count = len(scope)
            if count == 2:
                scope.append(next(v for v in range(1, len(selection)+1) if v not in scope))
            for corner in range(8):
                if ((corner & ((1 << count)-1)).bit_count() + (signs >> i & 1)) % 2:
                    rows.append(tuple(-v if corner >> t & 1 else v for t, v in enumerate(scope)))
        for y in range(1 << len(selection)):
            syndrome = 0
            for site, column in enumerate(selection):
                if y >> site & 1:
                    syndrome ^= column
            old, new = profile(raw, source[syndrome]), profile(rows, y)
            diff = [a-b for a, b in zip(old, new)]
            assert diff == [0, diff[3], -2*diff[3], diff[3]]
            if j == 1:
                assert old == new
            comparisons += 1
    return seen, tuple(minima), comparisons


def literal_puncture():
    rng = Random(1701)
    checks = changed = 0
    for s in (3, 4, 5):
        g = ProjectiveLines(s)
        signs = rng.getrandbits(len(g.lines))
        raw = g.raw_rows(signs)
        keep = {v: v for v in range(1, g.points)}
        small = _compact_rows(raw, keep, g.points - 1)
        assert len(small) == len(raw)
        for _ in range(32):
            x = rng.getrandbits(g.points)
            correct = x ^ g.linear[1] if x >> (g.points - 1) else x
            assert correct < 1 << (g.points - 1)
            large, reduced = profile(raw, x), profile(small, correct)
            assert large[0] == reduced[0] == (g.syndrome(x) ^ signs).bit_count()
            diff = [a - b for a, b in zip(large, reduced)]
            assert diff == [0, diff[3], -2 * diff[3], diff[3]]
            changed += bool(diff[3])
            checks += 1
    for t in (Fraction(1, 2), Fraction(1, 1 << 256)):
        for decorated in (False, True):
            _, h1, h2, h3 = thermal_table(decorated, t)
            assert (h2**2 == h1*h3) == decorated and h3 > h1
    return checks, changed


def geometry_controls():
    rng = Random(263)
    rows_checked = 0
    for s in (2, 3, 4, 5, 7):
        g = ProjectiveLines(s)
        signs = rng.getrandbits(len(g.lines))
        renamed = list(range(2, 2*g.order, 2))
        rng.shuffle(renamed)
        rows = [list(rng.sample([renamed[abs(v)-1] if v > 0 else -renamed[abs(v)-1]
                                 for v in row], 3)) for row in g.raw_rows(signs)]
        rng.shuffle(rows)
        other, names, observed = recognize_quartets(rows)
        old_point = {v: i + 1 for i, v in enumerate(renamed)}
        for j, (a, b, c) in enumerate(other.lines):
            x, y, z = (old_point[names[v]] for v in (a, b, c))
            assert x ^ y == z
            assert (observed >> j ^ signs >> g.line_index(x, y)) & 1 == 0
        rows_checked += len(rows)
    for s in range(7, 100):
        d = (1 << (s-1)) - 1
        assert d >= 8*s and s*d < (s+1)*(d-2)
    return rows_checked


if __name__ == "__main__":
    print("binary functional histograms", all_functionals(), flush=True)
    print("Fano width tests and minima (degree 2 or 3, degree 3)", exhaustive_fano_reprints(), flush=True)
    print("punctured signed profiles and bare discrepancies", literal_puncture(), flush=True)
    print("recognized literal rows on shuffled, renamed line tables", geometry_controls(), flush=True)
