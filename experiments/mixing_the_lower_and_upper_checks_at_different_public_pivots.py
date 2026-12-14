"""Exhaustive dual-sum test at distinct pivot sets for the two primes.

The sole operation from the published recognizer is its final certify call.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from linear_support_by_two_recovered_evaluation_spaces import certify


def pivots(q, rows):
    rows = [list(row) for row in rows]
    r = 0
    cols = []
    for c in range(len(rows[0])):
        p = next((z for z in range(r, len(rows)) if rows[z][c] % q), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        scale = pow(rows[r][c], -1, q)
        lead = [x*scale % q for x in rows[r]]
        rows = [[(a-row[c]*b) % q for a, b in zip(row, lead)] for row in rows]
        rows[r] = lead
        cols.append(c)
        r += 1
    return cols, rows[:r]


def check_matrix(q, generators):
    P, A = pivots(q, generators)
    n = len(A[0])
    H = []
    for i in range(n):
        if i in P:
            continue
        h = [int(j == i) for j in range(n)]
        for r, c in enumerate(P):
            h[c] = -A[r][i] % q
        H.append(h)
    for step in range(2):
        for i, row in enumerate(H):
            H[i] = [(x+2*y) % q for x, y in zip(row, H[i-1])]
    return H


def basis(q):
    pts = [(0, 0), (1, 0), (0, 1), (1, 1), (2, 2)] if q == 3 else [
        (0, 1), (0, 0), (1, 0), (2, 0), (3, 0)]
    B = [(1,)*5]+list(zip(*pts))
    for i in range(5):
        u = tuple(int(j == i) for j in range(5))
        if len(pivots(q, B+[u])[0]) > len(B):
            B.append(u)
    return tuple(B)


def prod(q, a, b):
    # t^2=-1 at three, t^2=-1-t at five.
    x, y = a
    u, v = b
    return ((x*u-y*v) % q, (x*v+y*u-(q == 5)*y*v) % q)


def lift(q, gens, coeffs):
    return tuple(sum(a*b for a, b in zip(c, coeffs)) % q for c in zip(*gens))


E = ((1, 0), (0, 1))
A = (((1, 1), (0, 1), (1, 2)), ((1, 0), (1, 1), (0, 1)))


def outer(q, S, deg, symbols, damage=False):
    for d in range(deg):
        for m in E:
            row = []
            for t, a in enumerate(symbols):
                x, y = prod(q, m, a)
                scalar = pow(t, d, q)
                if damage and t == 2:
                    y = 0
                row.extend(lift(q, S, (x*scalar, y*scalar)))
            yield tuple(row)


def printed(q, damage):
    B = basis(q)
    W = [tuple(int(j//5 == i) for j in range(15)) for i in range(3)]
    for i in range(2):
        W.extend(outer(q, B[1+2*i:3+2*i], 2-i, A[i], damage == i))
    H = check_matrix(q, W)
    assert len(H) == len(pivots(q, H)[0]) == 6
    return B, H


@lru_cache(None)
def dual(q, B):
    # Four local coordinates of a check which kills the base.
    d = {}
    for z in product(range(q), repeat=5):
        f = tuple(sum(x*y for x, y in zip(z, a)) % q for a in B)
        if not f[0]:
            d[f[1:]] = z
    assert len(d) == q**4
    return d


def census(q, damage):
    B, H = printed(q, damage)
    rows = [tuple(h) for h in H]
    result = certify(q, rows, 3, B[:1], B[1:3], B[3:], 2, 1)
    counts = Counter()
    minimum = 15
    record = None
    possible = dual(q, B)
    best = 15
    for c in product(range(q), repeat=6):
        if not any(c):
            continue
        w = lift(q, rows, c)
        minimum = min(minimum, sum(bool(x) for x in w))
        flags = []
        for i in range(3):
            z = w[5*i:5*i+5]
            assert sum(z) % q == 0
            flags.append([sum(x*y for x, y in zip(z, a)) % q for a in B[1:]])
        l = sum(any(f[:2]) for f in flags)
        h = sum(any(f[2:]) for f in flags)
        counts[l, h] += 1
        if damage is None:
            assert l in (0, 3) and h in (0, 2, 3)
            if l and h:
                a = sum((possible[tuple(f[:2]+[0, 0])] for f in flags), ())
                b = sum((possible[tuple([0, 0]+f[2:])] for f in flags), ())
                assert tuple((x+y) % q for x, y in zip(a, b)) == w
                drop = sum(x != 0 and y != 0 and (x+y) % q == 0 for x, y in zip(a, b))
                score = (sum(bool(x) for x in w), -drop, a, b, w)
                if record is None or score < record:
                    record = score
                best = min(best, score[0])
    if damage is None:
        assert result and result[0] == minimum == 6 and best == 6+(q == 5)
        a = q**2-1
        assert counts == {(3, 3): a*a*(a-1), (3, 2): 3*a*a, (0, 3): a*(a-1),
                          (0, 2): 3*a, (3, 0): a}
        assert record[1] == -4-(q == 5)
        assert len(pivots(q, H+list(record[2:4]))[0]) == 6
        print("minimum", q, record)
        # One internal transposition keeps all support sizes but loses admission.
        changed = [r[:10]+(r[11], r[10])+r[12:] for r in rows]
        assert certify(q, changed, 3, B[:1], B[1:3], B[3:], 2, 1) is None
        for i in range(2):
            for g in outer(q, B[1+2*i:3+2*i], 2-i, result[1+i]):
                assert all(sum(x*y for x, y in zip(g, r)) % q == 0 for r in rows)
    else:
        assert minimum == 3 and result is None
    print(q, damage, [u.index(1) for u in B[3:]], result, minimum, best, counts, flush=True)


if __name__ == "__main__":
    for p in (3, 5):
        for err in (None, 0, 1):
            census(p, err)
