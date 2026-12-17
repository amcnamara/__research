"""Signed proof check on the actual and synthetic address statistics.

A switched K4 is small enough for exact averages over all old words. It
tests the identities, not the asymptotic width of the larger expander.
--print replays one signed pair from the five-bit reduced generator.
"""
from fractions import Fraction
from itertools import combinations
from random import Random
from sys import argv
from unittest.mock import patch

from paying_for_one_direction_of_a_planted_clause_test import (
    admissible, bit, folded, project, signed_pair, signs, table, tap)


N = 9
PIN, SWITCH = 1 << 7, 1 << 8
WORDS = 1 << N


def source():
    edges = list(combinations(range(4), 2))
    stars = [sum(1 << i for i, e in enumerate(edges) if j in e)
             for j in range(4)]
    stars[1] ^= 1 | (1 << 6)
    stars.append(1 | (1 << 6) | PIN)
    clauses = [(s, a) for s in stars for a in range(2*PIN)
               if a & s == a and bit(a)]

    def binary(mask, forbidden):
        pad = 1 if not (mask & 1) else 2
        clauses.extend([(mask | pad, forbidden), (mask | pad, forbidden | pad)])

    binary(SWITCH | PIN, SWITCH)
    for i in range(8):
        binary(SWITCH | (1 << i), 1 << i)
    assert all(d.bit_count() == 3 and f & d == f for d, f in clauses)
    assert [w for w in range(WORDS)
            if all(d & w != f for d, f in clauses)] == [0]
    return stars, clauses


def signed_measure(stars, clauses):
    # The active branch has odd charge after the subdivided edge is pinned.
    weights = {}
    for edge_word in range(64):
        w = edge_word | ((1 - (edge_word & 1)) << 6) | PIN | SWITCH
        assert not bit(w & stars[-1])
        weights[w] = 1 + sum(signs(w & a) for a in stars[:-1])
    assert sum(weights.values()) == 64
    assert sorted(weights.values()) == [-1]*32 + [3]*32
    for mask, forbidden in clauses:
        assert sum(v for w,v in weights.items() if w & mask == forbidden) == 0

    moments = [sum(signs(w & a)*v for w,v in weights.items()) for a in range(WORDS)]
    assert moments[0] == 64 and set(moments) == {-64, 0, 64}
    # Each two-index principal minor is positive semidefinite.
    assert all(64**2 >= m*m for m in moments)
    # The opposite assignment has no signed weight. A singleton negative
    # atom equals the square of its own indicator, of Walsh norm one.
    a = min(weights, key=weights.get)
    assert weights[a] == -1
    val = sum(moments[j]*signs(a & j) for j in range(WORDS))
    assert val == -WORDS
    print("old names, clauses, signed support, negative mass, one atom",
          N, len(clauses), len(weights), Fraction(-32,64), Fraction(val,64*WORDS))
    return moments


def test(moments):
    rng = Random(202617)
    parts = [[rng.getrandbits(N+1) for _ in range(5)] for _ in range(5)]
    rows = folded(parts)
    live = project(rows, 1)
    assert len(set(r >> 1 for r in table(rows))) == 32
    # Public control. Zero satisfies the old clauses. Guess the first
    # linear total is zero and remove the known constant at this row.
    def score(q,z):
        return signs((z ^ q[0]) & 1)
    assert score(rows,live) == 1 and sum(score(rows,z) for z in range(32)) == 0
    totals = [0]*WORDS
    # Average over every value of one share, keeping the other 24 fixed.
    # The centered score is the linear character of the aggregate.
    active = []
    for p in range(2*WORDS):
        layout = [[p]+parts[0][1:]] + parts[1:]
        q = folded(layout)
        for w in range(WORDS):
            b = score(q,project(q,(w << 1) | 1))
            assert b == signs((q[0] >> 1) & w)
            totals[w] += b
        active.append(q[0] >> 1)
    assert totals == [2*WORDS] + [0]*(WORDS-1)
    den = len(active)
    signed = Fraction(sum(moments[p] for p in active),64*den)
    independent = Fraction(sum(moments[p ^ q] for p in active for q in active),
                           64*den**2)
    reused = Fraction(sum(moments[p ^ p] for p in active),64*den)
    assert (signed, independent, reused) == (0,0,1)
    print("old uniform row draws, aggregate, live, actual, uniform",
          den,rows,live,score(rows,live),0)
    print("signed gap, signed independent square, signed reused square",
          signed,independent,reused)
    return parts,live


def sharp():
    # Exact obstruction to removing the diagonal correction. All K-index
    # submatrices are PSD. The uniform coefficient vector has l1 norm 1.
    k, n = 8, 1 << 12
    off = Fraction(-1,k-1)
    assert all(1+(size-1)*off >= 0 for size in range(1,k+1))
    val = (1+(n-1)*off)/n
    assert k + k*(k-1)*val == Fraction(k*k,n)
    assert val < 0
    print("PSD size, total masks, dense square, limiting bound",k,n,val,off)


if __name__ == "__main__":
    stars, clauses = source()
    parts, live = test(signed_measure(stars, clauses))
    sharp()
    if "--print" in argv:
        with patch.object(tap,"generator",admissible):
            signed_pair(clauses,N,0,parts,live)
