"""Test exact missing triples, complete closure thresholds and arbitrary fair-mask fallbacks."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from bounded_parent_exchanges_on_three_partite_covers import RowColumnCovers
from pooled_insertions_on_three_partite_covers import (
    PooledCoverAssembly, fair_arrival_bound, gap, missing_triples, uniform_from_fair,
)


def prefix_controls():
    comparisons = 0
    for r in range(3, 10):
        family = RowColumnCovers(r, 1, spread=False, copies=1)
        src = family.source
        next_slot = src.offsets[2*r-1]
        prefix_mask = (1 << src.options[next_slot][0])-1
        raws = [family.unrank((cell//r)*family.bank_size) & prefix_mask for cell in family.checks[0]]
        for a in range(1, r+1):
            for selected in combinations(range(r), a):
                parents = [raws[i] for i in selected]
                for active, word in enumerate(raws):
                    assert missing_triples(word, parents) == gap(active, selected, 5)
                    comparisons += 1
    return comparisons


def actual_closure(initial, words, a, j):
    known = set(initial)
    tested = 0
    while known != words:
        old = known.copy()
        for pool in combinations(old, min(a, len(old))):
            union = 0
            for p in pool:
                union |= p
            for w in words-known:
                tested += 1
                if (w & ~union).bit_count() <= j:
                    known.add(w)
        if old == known:
            break
    return known, tested


def whole_graphs():
    totals = []
    checked = constructed = 0
    for r in (3, 4):
        family = RowColumnCovers(r, 1)
        raws = [family.unrank(i) for i in range(family.count)]
        row_set = set(raws[:family.first_column])
        marked = family.first_column+r-1
        for a in range(2, r):
            assembly = PooledCoverAssembly(family, a)
            first, complete = assembly.first_cost, assembly.threshold
            for j in sorted({first-1, first, complete-1, complete}):
                found, tested = actual_closure(assembly.bank, set(raws), a, j)
                expect = row_set if j < first else set(raws[:marked]) if j < complete else set(raws)
                assert found == expect
                checked += tested
            assert all(assembly.realize(i) == w for i, w in enumerate(raws))
            constructed += len(raws)
            star = raws[family.first_column]
            injected = min(missing_triples(star, pool) for pool in combinations(set(raws)-{star}, a))
            totals.append((r, a, first, complete, injected))
    family = RowColumnCovers(4, 2)
    assembly = PooledCoverAssembly(family, 3)
    for i in range(family.count):
        assert assembly.realize(i) == family.unrank(i)
        constructed += 1
    return totals, constructed, checked


def endpoint_controls():
    checked = 0
    for bits in range(4, 11):
        r = 1 << bits
        ends = {0, r-1, *(1 << j for j in range(bits)), *(r-1-(1 << j) for j in range(bits))}
        assert len(ends) <= 2*bits+2 < r
        for mask in range(r):
            zeros = [i for i in range(r) if (mask&i).bit_count() % 2 == 0]
            ones = [i for i in range(r) if (mask&i).bit_count() % 2]
            for order in (zeros+ones, zeros[::-1]+ones[::-1]):
                assert order[0] in ends and order[-1] in ends
                if bits <= 6:
                    positions = tuple(i for i, row in enumerate(order) if row in ends)
                    assert sum(gap(i, positions, 5) for i in range(r)) == r-len(ends)
                checked += 1
    return checked


def fair_controls():
    tails = adaptive = 0
    for n in range(1, 6):
        for d in (1, 2, 3):
            hist = [0]*(n+1)
            for masks in product(range(1 << n), repeat=d):
                union = 0
                for word in masks:
                    union |= word
                hist[n-union.bit_count()] += 1
            assert hist == [comb(n, j)*((1 << d)-1)**(n-j) for j in range(n+1)]
            tails += sum(hist)
    for a in (1, 2, 3):
        r, checks = 4, 4
        rows = tuple(1 << i for i in range(r))
        for donors in (1, 2, 3):
            hits = 0
            for masks in product(range(16), repeat=donors):
                pool = rows+masks
                hit = any(missing_triples(15, items) == 0 for items in combinations(pool, a))
                hits += int(hit)
                adaptive += 1
            assert F(hits, 16**donors) <= fair_arrival_bound(checks, r, a, donors)
    # A dyadic Chernoff bound after padding the check repetitions by sixteen.
    for s in range(1, 161):
        r = 4
        m = (1 << (r*s))+r*(1 << s)+r-1
        star = F(1, m)
        e = r*s*star**2
        cap = (s*e.denominator+e.numerator-1)//e.numerator
        bound = F(192*cap**3, 1 << (48*s))
        assert bound < star/F(1 << s) and F(1, cap) <= e/s
    return tails, adaptive


def fair_draws():
    rng = Random(87451)
    results = []
    for r, s in ((3, 1), (4, 1), (4, 2)):
        family = RowColumnCovers(r, s, spread=False, copies=1)
        sites = family.source.part_size
        a = (2*sites-1).bit_length()
        assert (1-F(1, 1 << a))**sites >= F(1, 2)
        words = {family.unrank(i) for i in range(family.count)}
        trials = 0
        for _ in range(32):
            word, calls = uniform_from_fair(family, a, rng)
            assert word in words and family.source.is_witness(word) and calls % a == 0
            trials += calls
        results.append((r, s, a, trials))
    return results


if __name__ == "__main__":
    print("missing triples in literal prefix encodings", prefix_controls(), flush=True)
    print("rows, arity, first/all/other-injected thresholds; constructed covers and union tests",
          whole_graphs(), flush=True)
    print("Walsh order endpoint certificates", endpoint_controls(), flush=True)
    print("fair mask histories and adaptive pool checks", fair_controls(), flush=True)
    print("exactly uniform reports from fair masks: size, mark count, arity and total calls", fair_draws(), flush=True)
