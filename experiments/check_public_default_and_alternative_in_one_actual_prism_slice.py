"""Count both distances at the actual field size after pricing every helper."""
from fractions import Fraction
from itertools import product
from math import isqrt

from check_projections_of_unique_three_sat_syndromes import clause, qsize
from normalized_cubic_slices_on_a_signed_three_sat_input import Pseudo, holds
from projected_distance_on_reached_regular_sat_syndromes import (
    NineCopies, clause_position, residue, roots, sizing,
)


def independent_roots():
    # Exhaustive Horner evaluations in four small extension fields.
    def mul(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            b >>= 1
            a <<= 1
        return residue(out, mod)

    def value(p, x):
        acc = 0
        for i in reversed(range(p.bit_length())):
            acc = mul(acc, x) ^ (p >> i & 1)
        return acc
    count = 0
    for mod in (3, 7, 11, 19):
        q = 1 << (mod.bit_length()-1)
        for p in range(1, 512):
            assert roots(p, q) == sum(value(p, x) == 0 for x in range(q))
            count += 1
    print("Root counts versus direct field evaluations", count)


def verify_positions(m, chart, solution, polynomial):
    word = m.extend(solution)
    z = {names[i]: v for names in chart for i, v in word.items()}
    assert sorted(z) == list(range(1,9*m.n+1))
    assert polynomial.bit_count() == 9*m.block_count
    assert all(z[a[m.p.marker]] == m.p.forced for a in chart)
    # Scan the actual lexicographic satisfying records, independently of
    # the faster encoder's forbidden-corner offset.
    for i in range(9):
        off = m.r*i
        length = 0
        for j in range(m.n):
            name = i*m.n+j+1
            assert (polynomial >> (off+2*j)) & 3 == 1 << z[name]
        for j, row in enumerate(m.raw(chart, i)):
            names = sorted(map(abs, row))
            assert len(set(names)) == 3 and all(v in z for v in names)
            assert holds(row, z)
            slot = 0
            for bits in product(range(2), repeat=3):
                values = dict(zip(names, bits))
                if not holds(row, values):
                    continue
                if all(values[v] == z[v] for v in names):
                    assert slot == clause_position(row, z)
                    assert (polynomial >> (off+2*m.n+7*j)) & 127 == 1 << slot
                slot += 1
            assert slot == 7
            length += 1
        assert length == m.num_clauses


def pseudo_guard(m, chart):
    # Reuse the normalized local cube of the old mode. Verify that no new
    # row reads any of its nonconstant symbols on either orientation.
    for bit in (0, 1):
        p = Pseudo(m.p, bit)
        diag = p.diagonal()
        assert all((diag & group).bit_count() % 2 == 1 for group in p.by_block)
        assert (diag >> p.groups[1][1]) & 1 == bit
        z = m.extend()
        z[1], z[2] = 1, bit
        allowed = {1,2,3,4,5} | set(range(m.p.n+1,m.n+1))
        vals = {names[i]: z[i] for names in chart for i in allowed}
        for t in range(9):
            for j, row in enumerate(m.raw(chart, t)):
                if j >= len(m.p.rows):
                    assert all(abs(v) in vals for v in row)
                    assert holds(row, vals)


def check_copies(eta, yes):
    rows = [clause(j) for j in range(7)]+[clause(6 if yes else 7)]
    m = NineCopies(eta, 3, rows)
    assert qsize(9*m.r) == m.q and (9*m.block_count) % 2
    assert m.n == 2912 and m.num_clauses == 3265
    assert m.adjust == (5,223) and m.count == 1433
    slot, default, zero = m.place()
    chart = m.name_maps(slot)
    assert default == m.selector(chart, m.extend())
    verify_positions(m, chart, None, default)
    pseudo_guard(m, chart)

    # All original bit choices. With data and switch fixed the gates,
    # links, local indicators, padding and every other helper are forced.
    solved = []
    for word in product(range(2), repeat=3):
        selector = m.selector(chart, m.extend(word))
        z = dict(enumerate(word, start=1))
        assert (selector is not None) == all(holds(row,z) for row in rows)
        if selector is not None:
            solved.append((word, selector))
    assert len(solved) == int(yes)
    natural = m.selector(m.name_maps(0, False), m.extend())
    for trial in {0, m.count//2, m.count-1}:
        charts = m.name_maps(trial)
        changed = m.selector(charts, m.extend())
        assert natural ^ changed == 15 << (8*m.r+2*m.p.n+4*trial)
        for word, _ in solved:
            # Moving the pair in all nine copies changes the repeated
            # polynomial. Its last-copy swap at this slot changes nothing.
            w = m.extend(word)
            part = m.selector(charts, w)
            assert part == m.selector(m.name_maps(trial, False), w)
            short = part & ((1 << m.r)-1)
            assert part == sum(short << (i*m.r) for i in range(9))

    q, r = m.q, m.r
    outside = Fraction((q-zero)**2,4*q*q)
    assert zero <= r
    if yes:
        word, selector = solved[0]
        verify_positions(m, chart, word, selector)
        part = selector & ((1 << r)-1)
        assert selector == sum(part << (i*r) for i in range(9))
        one = roots(selector, q)
        assert one >= 8*r
        within = Fraction((q-one)**2,4*q*q)
        assert 101*within < 99*outside
    else:
        one = None
        within = outside
    scaled = within*q**4
    assert scaled.denominator == 1
    bound = Fraction(123,500)
    assert (101*within/100 < bound) if yes else (99*within/100 > bound)
    print("Marker, SAT, names, rows, labels, slot, roots, best cost, normalized",
          eta, yes, 9*m.n, 9*m.num_clauses, 9*r, slot, zero, one,
          int(scaled), float(within), flush=True)


def pricing():
    wins = 0
    for n in (1, 100, 1297, 3000, 10**7, 10**16, 10**38):
        q, r, slots = sizing(n)
        assert r >= 10*(n+180)
        assert r - n - 18*(slots-1) >= 180
        assert q < 586*r and (q-1) % (9*r) == 0
        average = Fraction(q,slots)+2*isqrt(q)+1
        assert average < r
        gap = Fraction(99*(q-r)**2-101*(q-8*r)**2,400*q*q)
        assert gap > Fraction(1,1000)
        wins += 1
    # All allowed deficit residues and both block parities admit payment.
    for d in range(180, 208):
        for b in (0, 1):
            assert any((d-9*u) % 7 == 0 and (b+(d-9*u)//7) % 2
                       for u in range(14))
    print("Sizing tests, exact padding residues and two-sided price", wins, 56, float(gap))


def link_test():
    # Both literals of the third variable implement a single implication.
    checked = 0
    for word in product(range(2), repeat=9):
        passes = all((not a or b or c) and (not a or b or not c)
                     for a, b in zip(word, word[1:]+word[:1]) for c in (0, 1))
        assert passes == (len(set(word)) == 1)
        checked += 1
    print("Link patterns", checked)


if __name__ == "__main__":
    pricing()
    link_test()
    independent_roots()
    for marker in (0, 1):
        for present in (False, True):
            check_copies(marker, present)
