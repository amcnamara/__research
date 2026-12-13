"""Genuine centered fibers forcing the soft list, including a small dense solve."""

from collections import Counter
from itertools import product
from random import Random
from unittest.mock import patch

import finding_a_selector_in_centered_point_fibers as reader
from weak_literal_advice import polynomial_roots


def multiply(left, right, field):
    out = [0]*(len(left)+len(right)-1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            out[i+j] ^= field.table[x][y]
    return out


def candidate(rows, k, field):
    # Pick the strongest pairs at distinct evaluation points. No planted coefficients.
    points = sorted((-max(r.values()), x, min(r, key=lambda y: (-r[y], y)))
                    for x, r in enumerate(rows) if r)[:k]
    if len(points) < k:
        return (0,)*k
    p = [0]*k
    for _, x, y in points:
        term = [y]
        for _, z, _ in points:
            if x != z:
                inv = field.power(x ^ z, field.q-2)
                term = multiply(term, [field.table[inv][z], inv], field)
        for i, c in enumerate(term):
            p[i] ^= c
    return tuple(p)


def factored_interpolation(rows, k, field):
    """A sufficient interpolant from the priced rows alone. Caller checks degree."""
    p = candidate(rows, k, field)
    r = 0
    g = [1]
    for x, row in enumerate(rows):
        y = field.evaluate(p, x)
        r = max(r, row.get(y, 0))
        s = max((u for z, u in row.items() if z != y), default=0)
        for _ in range(s):
            g = multiply(g, [x, 1], field)
    # Round up to a power of two for a sparse expansion in characteristic two.
    r = 0 if not r else 1 << (r-1).bit_length()
    h = Counter()
    for i, c in enumerate(g):
        h[i, r] ^= c
        if r:
            for j, a in enumerate(p):
                h[i+j*r, 0] ^= field.table[c][field.power(a, r)]
    h = {ij: c for ij, c in h.items() if c}
    return max(i+(k-1)*j for i, j in h), h


def check_multiplicities(poly, rows, field):
    """Translate each polynomial term and directly test every required Hasse entry."""
    for x, row in enumerate(rows):
        for y, r in row.items():
            low = Counter()
            for (a, b), c in poly.items():
                for i in range(min(r, a+1)):
                    if i & a != i:
                        continue
                    for j in range(min(r-i, b+1)):
                        if j & b == j:
                            v = field.table[c][field.power(x, a-i)]
                            low[i, j] ^= field.table[v][field.power(y, b-j)]
            assert not any(low.values())


def direct(code, bits):
    # Dot products of ordinary binary words, without any frequency transforms.
    n = len(bits)
    m = sum(bits)
    score = {}
    for p in product(range(2), repeat=code.length):
        values = code.evaluate(p)
        word = [(h & y).bit_count() % 2 for y in values for h in range(code.q)]
        assert tuple(word) == tuple(code.encoding(p))
        score[p] = sum((m-n*z)*(1-2*b) for z, b in zip(bits, word))
    good = tuple(p for p, t in score.items() if t > 0 and
                 (500*t)**2 >= (63*n)**2*m*(n-m))
    return score, good


def replay(code, bits, dense):
    q = code.q
    n = q*q
    score, good = direct(code, bits)
    charge = reader.multiplicities
    original = reader.interpolate
    budget = []
    seen = []

    def pricing(scores, var, k):
        for p, t in score.items():
            assert sum(row[y] for row, y in zip(scores, code.evaluate(p))) == t
        rows, d = charge(scores, var, k)
        assert max(r for row in rows for r in row.values()) > 1
        budget.append(d)
        assert all(sum(row.get(y, 0) for row, y in zip(rows, code.evaluate(p))) > d for p in good)
        return rows, d

    def solve(rows, k, field):
        counts = Counter(r for row in rows for r in row.values())
        cost = sum(c*r*(r+1)//2 for r, c in counts.items())
        if dense:
            assert cost == 6 and counts == {1: 3, 2: 1} and budget == [4]
            d, h = original(rows, k, field)
        else:
            assert budget == [520] and cost > 15000
            d, h = factored_interpolation(rows, k, field)
        check_multiplicities(h, rows, field)
        assert d <= budget[0] and h
        roots = polynomial_roots(h, k, field)
        assert set(good) <= roots
        seen.append((cost, d, roots))
        return d, h

    with patch.object(reader, "multiplicities", pricing), patch.object(reader, "interpolate", solve):
        got = reader.centered_list(code, bits)
    assert len(seen) == 1 and got == good
    print("dense" if dense else "factored", "cost, upper, degree, roots, list",
          seen[0][0], budget[0], *seen[0][1:], got)
    return score, seen[0][2], got


def weak_fiber(q):
    # The exchanged pairs preserve weight. All other points have negative scores only.
    bits = [int(h % 2 == 0) for _ in range(q) for h in range(q)]
    rng = Random(7329)
    for a, m in enumerate((11, 12)):
        for pair in rng.sample(range(0, q//2, 2), m):
            for s in (0, 1):
                bits[a*q+2*pair+s] ^= 1
    return bits


def boundary(code, v, extra):
    bits = []
    q = code.q
    values = code.evaluate(v)
    assert [a for a, y in enumerate(values) if not y] == [0, 1]
    for a, y in enumerate(values):
        positive = [(h & y).bit_count() % 2 for h in range(q)]
        row = [1-((h >> int(y == 1)) & 1) for h in range(q)]
        if 2 <= a < 34:
            row = positive
        if a == 34:
            for b in (0, 1):
                indices = [h for h in range(q) if row[h] == b and positive[h] != b]
                assert len(indices) == q//4
                for i in indices[:extra]:
                    row[i] ^= 1
        assert sum(row)*2 == q
        bits.extend(row)
    return bits


def check():
    q = 256
    n = q*q
    code = reader.Evaluation(q, reader.Field(q).modulus, 4)
    v = (0, 1, 1, 0)
    for bit in (0, 1):
        assert reader.centered_list(code, [bit]*n) == ()
    weak = weak_fiber(q)
    score, roots, got = replay(code, weak, True)
    assert not got and reader.centered_list(code, weak) == ()
    previous = None
    for extra in (16, 17):
        bits = boundary(code, v, extra)
        score, roots, got = replay(code, bits, False)
        assert roots == {v} and score[v] == n*(4096+2*extra)
        assert got == (() if extra == 16 else (v,))
        if previous is not None:
            assert sum(x != y for x, y in zip(bits, previous)) == 2
        previous = bits
        print("scaled score", score[v]//n, "over", n//2)


if __name__ == "__main__":
    check()
