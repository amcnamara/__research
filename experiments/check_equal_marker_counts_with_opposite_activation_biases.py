"""Hold an entire two-contact boundary table fixed, changing extension weights."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod

import networkx as nx
from check_complete_activation_fibers_on_numbered_prism_triangles import (
    contract, projected_flags, shuffle)
from permuted_singletons_on_cycles_of_paired_prism_contacts import CycleContacts
from reading_triangle_choices_at_a_numbered_prism_marker import ChoiceCensus
from satisfying_paths_in_triangles_of_paired_prism_contacts import PathFormula

BASE = (12,15,6,18,21,0,24,11,10,27,3,4,1,13,14,2,16,17,5,19,20,7,22,23,8,25,26,9,28,29)
REAL = (2,5,7,8,10,11)


def turn(source, ids):
    altered = list(source)
    for i, j in zip(ids, ids[1:]+ids[:1], strict=True):
        altered[i] = source[j]
    return tuple(altered)


def open_table(s, *, all_rows=False):
    """An open packet has no wire from cell 5 to target 0.

    A tuple chooses the outgoing pair, if any, in every triangle. The
    incoming singleton at each internal vertex is determined by coverage.
    """
    assert sorted(s) == list(range(30)) and s[5] == 0
    assert all(i//3 != v//3 or i == v for i, v in enumerate(s))
    choices = [(-1,)+tuple(i for i in range(3*j,3*j+3) if all_rows or s[i] != i)
               for j in range(10)]
    result = Counter()
    for rows in product(*choices):
        if any(i >= 0 and i != 5 and rows[s[i]//3] in (-1,s[i]) for i in rows):
            continue
        # Cell 0 is covered by 1 or 2 only. Cell 5 can supply a contact
        # or stay silent if it is not supplying its two paired contacts.
        entry = int(rows[0] not in (1,2))
        path = sum(1 << k for k,i in enumerate(REAL) if rows[i//3] == i)
        for out in range(1 if rows[1] == 5 else 2):
            result[entry,out,path] += 1
    return result


def verify_table(s, a, b):
    assert nx.is_connected(nx.Graph([(i//3,j//3) for i,j in enumerate(s) if i != 5]))
    tab = open_table(s, all_rows=True)
    assert tab == open_table(s)
    expected = {(0,0,23):a, (0,0,43):b, (1,1,0):1, (1,0,0):1, (1,0,2):1,
                (1,0,18):2, (1,0,34):2, (1,0,22):a//2, (1,0,42):b//2}
    assert tab == expected and a + b == 16
    print("Open counts", sorted(tab.items()))


def nearest_change():
    candidates = allowed = balanced = 0
    for i,j in combinations([v for v in range(30) if v != 5],2):
        candidates += 1
        s = turn(BASE, (i,j))
        if any(i//3 == v//3 and i != v for i,v in enumerate(s)):
            continue
        allowed += 1
        tab = open_table(s)
        closed = {k: count for k, count in tab.items() if k[0] == k[1]}
        if closed.keys() != {(1,1,0), (0,0,23), (0,0,43)}:
            continue
        if closed[1,1,0] != 1 or sum(closed.values()) != 17:
            continue
        balanced += 1
        assert closed[0,0,23] == closed[0,0,43] == 8
    assert candidates == 406 and allowed == 356
    print("Two-position edits, simple, retained support and counts", candidates, allowed, balanced)


def ring(copies, seed):
    n = len(copies)
    s = [30*((i+1)%n if j == 5 else i)+target
         for i, (block, _, _) in enumerate(copies) for j,target in enumerate(block)]
    g = CycleContacts.triangle_system(s)
    raw, taps, flags, order = shuffle(g, [30*i+8 for i in range(n)], seed)
    counts, peak = contract(raw, taps)
    assert counts.keys() == {2} | {(b << 2) | 1 for b in range(1 << n)}
    assert counts[2][0] == 1 and sum(v[0] for v in counts.values()) == 16**n+1
    assert {order[i] for i in range(len(raw)) if counts[2][3] >> i & 1} == g.selection(set())
    for bits in range(1 << n):
        multiplicity, lo, hi, example = counts[4*bits+1]
        assert multiplicity == prod(c[1+((bits >> i) & 1)] for i,c in enumerate(copies))
        real = {30*i+j for i in range(n) for j in REAL}
        fixed = {30*i+j for i in range(n) for k,j in enumerate(REAL)
                 if (43 if bits >> i & 1 else 23) >> k & 1}
        assert all(projected_flags(w, flags) & real == fixed for w in (lo, hi, example))
    calls = []
    for invert in (0, 1):
        try:
            incumbent = ChoiceCensus(raw, taps[invert])
        except ArithmeticError as error:
            assert str(error) == "exact branch budget exceeded" and n >= 7
            calls.append("over 2000")
            continue
        assert incumbent.counts == ((16**n, 1) if invert else (1, 16**n))
        calls.append(incumbent.calls)
        for marked in (0, 1):
            labels = set(incumbent.selection(marked ^ invert, 0))
            assert int(taps[invert] in labels) == marked ^ invert
            assert all(len({raw[k][j] for k in labels}) == 6*g.n for j in range(3))
            assert len(labels) == 6*g.n
    print("Joined packets, zero input, all ones, peak", n, counts[1][0],
          counts[(4 << n)-3][0], peak, calls)


def tv(n):
    return Fraction(sum(comb(n,j)*abs(3**j - 3**(n-j)) for j in range(n+1)), 2*4**n)


if __name__ == "__main__":
    p = PathFormula(1, (), 1)
    assert p.contacts.sigma == BASE
    assert tuple(sorted(p.placement.ids.values())) == REAL
    zero = (BASE, 8, 8)
    left = (turn(BASE, (3,24,22)), 4, 12)
    right = (turn(BASE, (4,21,25)), 12, 4)
    for case in (zero, left, right):
        verify_table(*case)
    nearest_change()
    for j, arrangement in enumerate([(zero,), (left,), (right,), (left, right, zero),
                                     (left,)*7, (right,)*7, (left, right)*4]):
        ring(arrangement, 93818+j)
    print("Conditional total variations", [(n,tv(n)) for n in (1,3,7,15,31)])
    assert tv(7) > Fraction(4,5) and tv(31) > Fraction(99,100)
