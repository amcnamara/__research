"""Actual exposed triples first, then all affine probes of the right cut."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

from check_hidden_walsh_queries_at_prism_colors import all_masks, connected
from check_high_order_marker_marginals_on_linear_prism_colors import (
    connect, enumerate_piece, piece as left_piece,
)
from nonzero_multiplicity_on_the_hidden_matching_boundary import live, parity, piece


def flats(m):
    full = frozenset(range(1 << m))
    seen = {full}
    for b in range(1, 1 << m):
        half = frozenset(x for x in full if parity(x, b))
        seen |= {y for s in seen for y in (s & half, s-half)}
    return seen


def count(values, S, l):
    return tuple(sum(values[x] for x in S if parity(x, l)==y) for y in (0, 1))


def sample_distance(true, ref, W, S):
    # Pins include the guard as a free choice. Off means an off-only word
    # (x=0,g=0) with one atom. Live words are indexed by 1+2*x.
    n = len(S)
    p, q = true.total(), ref.total()
    if not n:
        assert true == ref
        return 0
    if n == 1:
        if 0 in S:
            assert p-q in (0, 1)
        return 0
    assert q and p
    # Bound H^2=1-affinity by the mass at a missing point and the
    # sum of squared relative errors elsewhere, with no square roots.
    if 1 in true:
        assert true[1] <= 1
    assert ref[1] == 0
    H = F(true[1], p)
    for y, value in ref.items():
        H += (F(true[y], p)-F(value, q))**2 / F(value, q)
    assert H <= F(6, n*W)
    return H


def probes(m, a, d, observed):
    W = 1 << m
    stats = Counter()
    max_error = 0
    for S in flats(m):
        n = len(S)
        rank = m-(n.bit_length()-1) if n else 0
        # Every joint affine restriction of live variables and the guard
        # leaves a flat on the live slice with zero or one off-guard atom.
        for off in range(2):
            actual = Counter({1+2*x:observed[1+2*x] for x in S if observed[1+2*x]})
            ref = Counter({1+2*x:W for x in S if x})
            if off:
                actual[0] = ref[0] = observed[0]
            max_error = max(max_error, sample_distance(actual, ref, W, S))
            stats["sample"] += 1
            stats["empty"] += not actual
            stats["zero"] += 0 in S
            for l in range(1<<m):
                ans = count(actual, actual, l<<1)
                old = count(ref, ref, l<<1)
                residual = tuple(2*(z-y)-sum(parity(l,x)==i for x in S)
                                 for i,(z,y) in enumerate(zip(ans,old,strict=True)))
                expect = tuple(sum((-1)**(parity(a,x)^d) for x in S if parity(l,x)==i)
                               for i in (0,1))
                assert residual == expect
                if n:
                    ann = {b for b in range(1<<m) if len({parity(b,x) for x in S})==1}
                    exceptional = ann | {b ^ l for b in ann}
                    assert len(ann)==1<<rank and any(residual)==(a in exceptional)
                else:
                    assert residual==(0,0)
                stats["count"] += 1
    print('Affines, m, a, d, flat count, maximum distance bound, probes',
          m, a, d, len(flats(m)), float(max_error), stats, flush=True)
    return stats


def check(m, masks):
    left, holes = left_piece(m, None)
    choices = enumerate_piece(left, holes)
    assert Counter(v for v,_ in choices)=={0:1,1:2}
    common = None
    marginals = {}
    stats = Counter()
    for a,d in product(masks, range(2)):
        right, other = piece(m, a, d)
        assert holes==other
        data, split = connect(left, right, holes)
        assert connected(data) and len(data)==162*(12*m+3)
        contact = set(holes) | {3*left.m+h for h in holes}
        front = [(i, edge) for i,edge in enumerate(data)
                 if i < 9*left.m or edge[2] in contact]
        cut = tuple(right.parts()[2][h] for h in holes)
        rows = enumerate_piece(right, holes)
        snap = front, cut, len(data), len(rows), right.default, split.program.default
        if common is None:
            common = snap
        assert common==snap
        values = Counter()
        for port, word in rows:
            x = sum(((word >> (row[0]-1))&1)<<j for j,row in enumerate(cut))
            assert x == port
            values[x] += 1
        expected = Counter({1+2*x:live(m,a,d,m,x) for x in range(1<<m)})
        expected[0] = 1
        assert values==expected
        for mask in range(1<<m):
            if mask.bit_count() >= (m+1)//2:
                continue
            subset = (mask<<1) | 1
            counts = Counter(v & subset for v,_ in rows)
            assert counts==marginals.setdefault(mask,counts)
        stats += probes(m,a,d,values)
        sums = [0,0]
        for (v,z),(port,word) in product(choices,rows):
            combined = z | (word << (9*left.m))
            valid = all(sum((combined>>(i-1))&1 for i in row)==1 for row in split.rows)
            assert valid == (v==port)
            stats["join"] += 1
            if valid:
                y = split.lift(combined)
                assert split.decode(y)==combined and ((y>>3)&1)==v
                sums[v] += 1
                stats["lift"] += 1
        assert sums==[1,2-2*d]
        print("Matching m a d, rows, right, joins",m,a,d,len(data),len(rows),sums, flush=True)
    print("All tested",stats,flush=True)


if __name__ == "__main__":
    check(2, all_masks(2))
    check(3, [5, 6])
