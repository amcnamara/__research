"""Exact affine-flat controls for guarded raw AND and XOR clause packets."""

from collections import Counter
from fractions import Fraction
from itertools import product


def dot(row, word):
    return (row & word).bit_count() % 2


def linear_spaces(n):
    found = {frozenset({0})}
    for value in range(1, 1 << n):
        found.update(s | {x ^ value for x in s} for s in tuple(found))
    return found


def all_flats(n):
    for s in linear_spaces(n):
        seen = set()
        for y in range(1 << n):
            if y in seen:
                continue
            flat = {x ^ y for x in s}
            seen.update(flat)
            yield flat


def good_and(row):
    u, v, t = (row >> i & 1 for i in range(3))
    return t == u*v


def good_words(anchor):
    return {x for x in range(16) if good_and(x & 7) and (x>>3) == (anchor ^ (x>>2 & 1))}


def local_tables():
    four = {rank: 0 for rank in range(5)}
    three = {rank: 0 for rank in range(4)}
    for flat in all_flats(3):
        rank = len(flat).bit_length()-1
        three[rank] = max(three[rank], sum(good_and(x) for x in flat))
    for flat in all_flats(4):
        rank = len(flat).bit_length()-1
        for a in (0, 1):
            four[rank] = max(four[rank], len(flat & good_words(a)))
    assert tuple(three.values()) == (1, 2, 3, 4)
    assert tuple(four.values()) == (1, 2, 3, 4, 4)
    for u, v, t, w, x in product((0, 1), repeat=5):
        and_word, xor_word = u + 2*v + 4*t, t + 2*w + 4*x
        bad_and = [f for f in range(8) if not good_and(f)]
        bad_xor = [f for f in range(8) if f.bit_count() % 2]
        cost = sum(and_word == f for f in bad_and) + sum(xor_word == f for f in bad_xor)
        assert cost == (t != u*v) + (w != (x ^ t))
    return tuple(three.values())


def check_root_fidelity():
    # Rational temperature whose square roots of the correct and wrong weights
    # have a common rational factor which cancels in the squared comparison.
    weights = (Fraction(0), Fraction(1, 32), Fraction(1, 8), Fraction(1, 2), Fraction(1))
    h = local_tables()
    maxima = []
    checks = 0
    counts = Counter()
    for flat in all_flats(6):
        dist = [0, 0, 0]
        for word in flat:
            fails = int(not good_and(word & 7)) + int(not good_and(word >> 3))
            dist[fails] += 1
        counts[len(flat), *dist] += 1
    assert sum(counts.values()) == 26387
    for s in weights:
        # s = sqrt(eta). One-block affinity squared has denominator 4(1+s^2).
        lam2 = max((h[r]+((1<<r)-h[r])*s)**2 / ((1<<r)*4*(1+s*s)) for r in range(4))
        achieved = Fraction(0)
        for (size, a, b, c), mult in counts.items():
            value = (a+b*s+c*s*s)**2/(size*16*(1+s*s)**2)
            assert value <= lam2**2
            achieved = max(achieved, value)
            checks += mult
        assert achieved == lam2**2
        if s < 1:
            assert achieved < 1
        maxima.append(lam2)
    return checks, maxima


def check_selection():
    # Two gate anchors are one old free bit and its complement. The three local
    # equations per gadget protect all printed clauses with the old bit free.
    selected_rows = []
    all_clauses = []
    for k in range(2):
        u, v, t, w = (4*k+i for i in range(4))
        anchor = 8
        for f in range(8):
            if good_and(f):
                continue
            sites = (u, v, t)
            all_clauses.append((sites, f))
            # At u=t=0 a bad row differs in u if u=1, in t otherwise.
            selected_rows.append((1 << (u if f & 1 else t), 0))
        for f in range(8):
            if f.bit_count() % 2 == k:
                continue
            sites = (t, w, anchor)
            all_clauses.append((sites, f))
            selected_rows.append(((1 << t, 0) if f & 1 else ((1 << w) | (1 << anchor), k)))
    words = [x for x in range(512) if all(dot(r, x) == a for r, a in selected_rows)]
    assert len(words) == 8
    for x in words:
        for sites, forbidden in all_clauses:
            assert sum(((x >> j) & 1)<<i for i, j in enumerate(sites)) != forbidden
    return len(selected_rows), len(words)


if __name__ == "__main__":
    checks, maxima = check_root_fidelity()
    print('Two-block exact squared-affinity checks:', checks)
    print('Optimal one-block squared affinities:', ', '.join(map(str, maxima)))
    print('Selected local equations and surviving words:', *check_selection())
