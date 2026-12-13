"""Test both affine bit restrictions and dual certificates on the covered biclique."""
from collections import Counter
from itertools import product, combinations
from random import Random

from affine_switches_in_a_public_monomial_order import mix
from a_minimum_list_for_later_public_quadratic_conditions import basis
from filtering_a_hidden_binary_system_by_one_more_quadratic import filtered, unknown, pullback
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import (
    decide, restrict, acquire, saturated, maximal, preserving, polar_space)
from testing_one_omitted_quadratic_on_a_signed_public_pair import base
from testing_public_signed_triples_without_a_complete_border import encode


def ev(h, x):
    return sum((x & m) == m for m in h) % 2


def words(n, rows):
    return {x for x in range(1 << n) if not any(ev(h, x) for h in rows)}


def disguise():
    # Each hidden word is supported on at most one of the two shores.
    forms = mix(10, Random(37))
    inverse = {sum((((2*y+1) & r).bit_count() & 1) << i for i,
                   r in enumerate(forms)): y for y in range(1024)}
    assert len(inverse) == 1024
    true = {inverse[x] for x in range(1024) if not x & 31 or not x >> 5}
    assert len(true) == 63 and true == words(10, base(5))
    return forms, inverse, true


def bits_trial():
    rows = base(5)
    q = {3, 12, 48}
    forms, inv, full = disguise()
    assert decide(10, rows)[1] == 684 and ev(q, 684) == 1
    actual = {y for y in full if not ev(q, y)}
    assert len(actual) == 44
    hist = Counter()
    for shift, subset, value in product((0, 5), range(1, 32), (0, 1)):
        v = 0
        for i in range(5):
            if subset >> i & 1:
                v ^= forms[i+shift]
        pin = {1 << j for j in range(10) if v >> (j+1) & 1}
        if (v & 1) != value:
            pin.add(0)
        expect = {y for x, y in inv.items() if y in full and (
            x & (subset << shift)).bit_count() % 2 == value}
        assert len(expect) == (16 if value else 47)
        n, restricted, back = restrict(10, rows, [pin])
        assert n == 9
        pool = words(n, restricted)
        assert {back(y) for y in pool} == expect
        assert words(n, saturated(n, restricted)) == pool
        # Supply q in the old coordinates and adjoin the chosen affine pin.
        z, _ = filtered(10, rows+[pin], q)
        target = expect & actual
        assert (z in target) if target else z is None
        y, _ = filtered(n, restricted, pullback(n, q, back))
        assert (back(y) in target) if target else y is None
        hist[value, len(target)] += 1
    assert hist == {(0, 32): 38, (1, 12): 38, (0, 34): 16, (1, 10): 16,
                    (0, 36): 5, (1, 8): 5, (0, 28): 3, (1, 16): 3}
    print('free restrictions', hist)


def dual(n, rows, degree):
    actual = words(n, rows)
    listed = [z for z, _ in basis(n, rows, degree)]
    assert len(listed) == len(set(listed)) and set(listed) <= actual
    # Eliminate evaluation columns in the entire space of tests on this list.
    # Retain the actual distinguishing polynomial for each pivot.
    E = {}
    for term in range(1 << n):
        if term.bit_count() > degree:
            continue
        poly = {term}
        col = sum(((x & term) == term) << i for i, x in enumerate(listed))
        while col:
            j = col.bit_length()-1
            if j not in E:
                E[j] = col, poly
                break
            col ^= E[j][0]
            poly ^= E[j][1]
        else:
            assert all(not ev(poly, x) for x in actual)
    assert len(E) == len(listed) == 31 and len(actual) == 63
    sizes = Counter()
    for j, z in enumerate(listed):
        v = 1 << j
        h = set()
        while v:
            a, g = E[v.bit_length()-1]
            h ^= g
            v ^= a
        assert [x for x in listed if ev(h, x)] == [z]
        hits = {x for x in actual if ev(h, x)}
        sizes[len(hits)] += 1
        answer, _ = filtered(n, rows, h ^ {0})
        assert answer in hits
    assert min(sizes) == 8
    print('all words, degree, rank, distinguishing weights', len(actual), degree, len(listed), sizes)
    return listed


def pressure():
    rows = base(5)
    k = 10
    low = saturated(k, rows)
    U, _, _, _ = maximal(k, preserving(k, polar_space(k, low)))
    first = U[0]
    assert len(U) == 5
    _, inverse, actual = disguise()
    expected = {(x, y) for x, y in inverse.items() if y in actual}
    masks = [m for m in range(1, 1024) if all(((x & m).bit_count()+(y & first).bit_count() +
                                              (inverse[0] & first).bit_count()) % 2 == 0 for x, y in expected)]
    assert first == 899 and masks == [21]
    print('selected bit on displayed and hidden names', first, masks)
    for bit in (0, 1):
        q = {1 << i for i in range(10) if first >> i & 1}
        if bit:
            q.add(0)
        z, trace = filtered(k, rows, q)
        assert z in actual and ev(q, z) == 0 and trace[0] == ('bit', 10, 5, 1+bit, bit)
        print('enforced', bit, z, trace[0])


def signed():
    for polarity in (0, 1):
        for good in (False, True):
            T = base(5)
            T[14] ^= T[0]
            q = ({3, 12, 48} ^ T[0]) if good else (T[-1] ^ T[1] ^ {0})
            rows, held = encode(10, T+[q], polarity, 10+polarity, preserve=True)
            n, R, expand, _, free = acquire(rows)
            assert n == 10 and not free
            ground = words(n, R)
            chosen, omitted, _ = unknown(n, R)
            assert len(ground) == 44*good
            if good:
                assert chosen in ground and omitted == [12, 7][polarity]
                core = R[:omitted]+R[omitted+1:]
                first = decide(n, core)[1]
                assert first in words(n, core) and first not in ground
                listed = dual(n, core, 2)
                live = set(listed) & ground
                assert len(live) == [25, 20][polarity]
                for x in ground:
                    word = expand(x)
                    assert all(any(word[abs(t)] == (t > 0) for t in r) for r in rows)
                assert expand(chosen)[held] == polarity
                print('signed', polarity, len(rows), omitted, first, len(ground), len(live))
            else:
                assert chosen is None
                print('contradiction', polarity, len(rows))


def flats():
    _, inv, actual = disguise()
    family = set()
    for m, n in combinations(range(1, 32), 2):
        for b, c in ((0, 1), (1, 0), (1, 1)):
            for shore in (0, 5):
                F = frozenset(inv[x << shore] for x in range(32) if
                              (x & m).bit_count() % 2 == b and (x & n).bit_count() % 2 == c)
                assert len(F) == 8 and F <= actual
                family.add(F)
    visits = Counter(x for S in family for x in S)
    assert len(family) == 930 and visits == dict.fromkeys(actual-{inv[0]}, 120)
    print('flat count, hits at centre, hits at others',
          len(family), visits[inv[0]], set(visits.values()))


if __name__ == '__main__':
    bits_trial()
    assert len(dual(10, base(5), 2)) == 31

    pressure()
    signed()
    flats()
