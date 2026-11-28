"""Check literal affine gates, all seven sign translations, complete lifts and native row addresses."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

from balanced_native_witnesses_from_seven_windows import (
    balanced_physical_layout, balanced_source, count_from_reference_bits, extend_word, precise_strengths,
    precision_padding, recurrence, reference_switch,
)
from common_physical_table_on_a_universal_clause_graph import enabled_raw_corners
from native_witness_weights_on_the_common_template import maximum_weight, witness_factors


def evaluate(rows, word):
    return all(any(((word >> (abs(v)-1)) & 1) != (v < 0) for v in row) for row in rows)


def orbit():
    H = witness_factors()
    nonzero = set(product((0,1), repeat=3)) - {(0,0,0)}
    scale = prod(H[v] for v in nonzero)
    words = {a: recurrence(a) for a in H}
    assert all(w[:2] == w[7:] for w in words.values())
    for a in nonzero:
        assert {words[a][i:i+3] for i in range(7)} == nonzero
    checked = 0
    for x, w in words.items():
        relative = []
        for f, z in words.items():
            factor = prod(H[tuple(w[i+j] ^ z[i+j] for j in range(3))] for i in range(7))
            assert factor == (scale if f != x else 0)
            relative.append(factor)
        for selected in range(256):
            weights = prod(h for j,h in enumerate(relative) if selected >> j & 1)
            forbidden = selected >> int(''.join(map(str,x)), 2) & 1
            assert weights == (0 if forbidden else scale**selected.bit_count())
            checked += 1
    return checked, scale


def complete_small():
    H = witness_factors()
    words = valid = 0
    for n, formula in ((0, []), (0, [()]), (1, []), (1, [(-1,)]), (1, [(1,),(-1,)]),
                       (1, [(1,1,-1)]), (1, [(-1,-1),(-1,)])):
        size, rows = balanced_source(n, formula)
        assert size == 13 and len(set(rows)) == len(rows)
        padded, _ = enabled_raw_corners(n, formula)
        masks = [(sum(1<<(abs(v)-1) for v in row), sum(1<<(-v-1) for v in row if v<0)) for row in rows]
        counts = Counter()
        weights = set()
        for old in range(1 << size):
            words += 1
            if not all((old & mask) != bad for mask, bad in masks):
                continue
            raw = old & ((1 << n)-1)
            assert evaluate(formula, raw)
            assert old == extend_word(padded, old & ((1<<padded)-1), (old >> padded) & 1)
            counts[raw] += 1
            weights.add(maximum_weight(old, rows, H))
            valid += 1
        assert all(counts[x] == (2**(padded-n+1) if evaluate(formula,x) else 0) for x in range(1<<n))
        assert len(weights) <= 1 and all(w > 0 for w in weights)
    return words, valid


def full_lifts():
    H = witness_factors()
    checks = 0
    for n, source in ((2, [(1,2),(-1,2)]), (3, [(1,2,3),(1,-2,3),(-1,2,-3),(1,1,-1)]),
                      (4, [(1,2,3),(-2,3,4),(1,4),(2,-2)])):
        padded, _ = enabled_raw_corners(n, source)
        size, rows = balanced_source(n, source)
        assert size == padded+1+9*comb(padded,3) and len(rows) == len(set(rows))
        common = None
        for raw in range(1 << padded):
            for pad in (0,1):
                word = extend_word(padded,raw,pad)
                assert evaluate(rows,word) == evaluate(source,raw)
                if evaluate(source,raw):
                    w = maximum_weight(word, rows, H)
                    if common is None:
                        common = w
                    assert w == common > 0
                checks += 1
    return checks


def reference_counts():
    checks = 0
    for n, formula in ((0, []),(0,[()]),(2,[(1,2),(-1,-2)]),(3,[(1,2,3),(1,-1,2)]),
                       (3,[(1,1,-1),(-2,-2,3),(-3,-1,-2)]),(3,[(1,),(-1,),()])):
        target = sum(evaluate(formula, x) for x in range(1<<n))
        for j in range(n+1):
            count, rows, switch = reference_switch(n,formula,j)
            tally = Counter((word >> (switch-1)) & 1 for word in range(1<<count) if evaluate(rows,word))
            assert (tally[0],tally[1]) == (1<<j,target)
            checks += 1<<count
    return checks


def calibrated_counts():
    checks = 0
    for n in range(9):
        for count in range(1+(1<<n)):
            for sign in (-1,1):
                eps = Q(1,8)
                def estimate(j):
                    odds = Q(count,1<<j)*(1+sign*eps/8)
                    return max(0, min(1, odds/(1+odds) + (-1)**j*sign*eps/64))
                value = count_from_reference_bits(n,estimate)
                assert (1-eps)*count <= value <= (1+eps)*count
                checks += 1
    return checks


def original_path():
    # The complete printed clauses are indexed. No native draw or dense row array is assumed.
    layout, bounds = balanced_physical_layout(1, [(-1,)], 1, tolerance=Q(1, 8))
    ring = layout.ring
    addresses = (0,1,2,11,2*(layout.distance+1)*layout.blocks-1,
                 (layout.distance+1)*ring.work,layout.demand_after,ring.total-1)
    for pos in addresses:
        row = layout.row(pos)
        assert row == ring.row(layout.original(pos)) and len(row) in (1,2,3,4)
    m = layout.code.cut.m
    assert m == 48*comb(15,3) and 100*m*bounds['replication']*bounds['error'] <= Q(1,256)
    for j in (0,1,2,3,4,len(layout.code.cut.edges)-1):
        assert layout.term_sign(j,layout.row) == layout.code.cut.edges[j][2]
    return m, ring.total.bit_length(), len(addresses)+6


def accuracy_budgets():
    checks = 0
    for eps in (Q(1,8), Q(3,101), Q(1,1<<70), Q(1,1<<500)):
        b = precision_padding(eps)
        assert 2**b * eps >= 64
        for r in (1,2):
            for m in (max(48,b),2**3200):
                d = precise_strengths(m,r,eps)
                assert 100*m*d['replication']*d['error'] <= eps/32 and d['tail_per_clause'] <= 1
                checks += 1
    return checks


if __name__ == "__main__":
    print("seven-window subset identities and constant weight", orbit(), flush=True)
    print("complete printed affine words and passing lifts", complete_small(), flush=True)
    print("larger signed raw lifts and reference circuit words", full_lifts(), reference_counts(), flush=True)
    print("calibrated count outputs and precision certificates", calibrated_counts(), accuracy_budgets(), flush=True)
    print("physical program length, native row-count bits and addresses", original_path())
