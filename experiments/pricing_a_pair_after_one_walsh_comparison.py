"""Deterministic tests for the erroneous two-argument joint measurement.

Use --physical for the actual six-bit signed files. Full sign enumeration
is only used for the dimension-four benchmark.
"""
from fractions import Fraction as F
from itertools import product
from math import sqrt
from random import Random
import sys

from controlled_sweeps_across_mounted_copy_cycles import CASES, bad, source
from sampling_a_prefix_through_shared_coherent_memory import original_scores


def raw(i, j):
    return (-1)**((i & j).bit_count())


def entry(k, i, j):
    return (-1)**sum((i >> (2*a)) & 3 == (j >> (2*a)) & 3 for a in range(k))


def mean(v):
    return sum(v)/len(v)


def inner(u, v):
    return sum(a*b for a, b in zip(u, v))


def apply(T, x):
    return [inner(row, x) for row in T]


def unit(n, i):
    return [int(j == i) for j in range(n)]


def matrix(k, bent):
    s, n = 2**k, 4**k
    return [[F(entry(k, i, j) if bent else raw(i, j), s) for j in range(n)] for i in range(n)]


def charges(T, v, f, g):
    """v is the list (reported pair, vector, weight) of rank-one effects."""
    n = len(T)
    p, q = apply(T, f), apply(T, g)
    phi = inner(f, q)/n
    correct, mass = 0, 0
    for (i, j), vec, w in v:
        a, b = inner(vec, f), inner(vec, q)
        mass += w*(a*a+b*b)/(2*n)
        correct += w*(a*f[i]+b*g[j])**2/(4*n)
    assert abs(mass-1) < 1e-10
    # The raw zero-column rule.
    if all(T[i][0] == T[0][0] for i in range(n)):
        assert sum((f[i]*f[i]+g[0]*q[i])**2 for i in range(n))/(4*n) == (1+T[0][0])/2
    # Initial trial: unnormalized positive combinations, then spread the
    # remainder uniformly. The common residual effect is positive by CS.
    u, v, a, b = map(mean, (f, g, p, q))
    pilot = (1+u*a+v*b+phi**2 + u*v*(2*phi-u*v-a*b))/4
    return correct, (1+pilot)/2


def check_frame(v):
    n = len(v[0][1])
    for a, b in product(range(n), repeat=2):
        assert abs(sum(w*t[a]*t[b] for _, t, w in v)-int(a == b)) < 1e-10


def check_flag(T, v):
    """Two controlled embeddings, clean selector and one amplification step."""
    n = len(T)
    count = sum(x > 0 for x in T[0])
    alpha = sqrt(count/(n+2*sqrt(n)))
    for h in range(n):
        z = [alpha*(r-1/n)+0.5/n for r in unit(n, h)]
        y = apply(T, z)
        good = [(z[i]+y[j])/(2*sqrt(count)) for (i, j), _, _ in v]
        assert abs(inner(good, good)-.25) < 1e-12
        for t in range(n):
            c = sum(g*row[t]/2 for g, (_, row, _) in zip(good, v))
            assert abs(c-.25*int(t == h)) < 1e-12
        for g, (_, row, _) in zip(good, v):
            assert abs(3*g-4*.25*g-row[h]) < 1e-12


def regular(k):
    T, s, n = matrix(k, True), 2**k, 4**k
    A, B = 1/sqrt(n+2*s), 1/sqrt(2*(n+s))
    d = 2*(1-B/A)
    v = [((i, j), [A*(int(i == l)+float(T[j][l])-d/n) for l in range(n)], 1)
         for i, j in product(range(n), repeat=2) if T[i][j] > 0]
    if k <= 2:
        check_frame(v)
        check_flag(T, v)
    assert len(v) == n*(n+s)//2
    ell = A*(1+1/s-2/n)+2*B/n
    optimum = (1+(n+s)/2*ell**2)/2
    cases = list(product(product((1, -1), repeat=n), repeat=2)) if k == 1 else []
    if not cases:
        rng = Random(4111)
        cases = [(tuple(rng.choice((-1, 1)) for _ in range(n)),
                  tuple(rng.choice((-1, 1)) for _ in range(n))) for _ in range(12)]
    samples = []
    for f, g in cases:
        score, pilot = charges(T, v, f, g)
        x, y = apply(T, g), apply(T, f)
        u, w = mean(f), mean(g)
        phi = inner(f, x)/n
        a = [p*q for p, q in zip(f, x)]
        b = apply(T, [p*q for p, q in zip(g, y)])
        norm = mean([(a[i]+b[i]-d*(u*x[i]+w*f[i]))**2 for i in range(n)])
        bias = .5+(n/2*((1-d)*(u*u+w*w)+(phi-d*u*w)**2)
                     + s/4*(norm-d*d*(u*u+w*w)))/(n+2*s)
        assert abs(2*score-1-bias) < 1e-10 and bias >= .5-1e-10
        samples.append((score, pilot))
    if k == 1:
        for p, q in product(range(1, 4), repeat=2):
            if p != q:
                f, g = [[raw(i, j) for i in range(n)] for j in (p, q)]
                assert abs(charges(T, v, f, g)[0]-.75) < 1e-12
        assert abs(mean([a for a, b in samples])-optimum) < 1e-10
        assert abs(min(a for a, b in samples)-.75) < 1e-10
        assert (min(b for a, b in samples), mean([b for a, b in samples])) == (F(5, 8), F(23, 32))
        print("corrected four preliminary worst/mean", F(5, 8), F(23, 32))
    print("regular", n, "sign pairs", len(samples), "mean optimum", optimum)
    return v


def prices(a):
    b = (4-7*a+a*a)/(5+a)
    A, B, C = 1/(4*a), 1/(4*b), 2/(3-a)
    t = (1+b)/(2-a-b)
    p = 2*B*B/(3*(1+t)*(1+t))
    q = C*C-2*p
    return 2*p*(1+3*t)**2+q-4*A*A, A, B, C, t, p, q


def raw_certificate():
    lo, hi = F(29, 100), F(3, 10)
    assert prices(lo)[0] < 0 < prices(hi)[0]
    for _ in range(60):
        a = (lo+hi)/2
        if prices(a)[0] < 0:
            lo = a
        else:
            hi = a
    _, A, B, C, t, p, q = prices(lo)
    assert A > F(3, 4) and min(A, B, C) > F(1, 4) and p > 0 and q > 0
    assert 1/(12*A)+2/(3*C) == 1
    # Permute the last three Fourier addresses to put all positive
    # nonzero-by-nonzero entries on the diagonal.
    T = [[F(1 if i == j or not i*j else -1, 2) for j in range(4)] for i in range(4)]
    plus, minus = [3, 1, 1, 1], [-1, 1, 1, 1]
    def inverse(x):
        u, v = inner(x, plus)/F(12), inner(x, minus)/F(4)
        return [a*u/A+b*v/B+(c-a*u-b*v)/C for a, b, c in zip(plus, minus, x)]
    frame = []
    for i in range(1, 4):
        w = inverse([F(a+b, 2) for a, b in zip(unit(4, i), T[i])])
        u = inverse([a+t*b for a, b in zip(unit(4, i), T[0])])
        assert inner(w, T[i]) == w[i] == 1
        assert inner(u, T[0]) == 2 and u[i] == 2*t
        frame.extend([((i, i), w, q), ((i, 0), u, p), ((0, i), apply(T, u), p)])
    check_frame(frame)
    T0 = matrix(1, False)
    frame = [((i, (0, 2, 1, 3)[j]), v, h) for (i, j), v, h in frame]
    values = [charges(T0, frame, f, g)
              for f, g in product(product((1, -1), repeat=4), repeat=2)]
    optimum = F(1, 2)+(A+B+2*C)/8
    assert abs(mean([a for a, b in values])-optimum) < 1e-12
    assert (min(b for a, b in values), mean([b for a, b in values])) == (F(39, 64), F(351, 512))
    print("raw four preliminary worst/mean", F(39, 64), F(351, 512))
    print("raw mean optimum", float(optimum), "bisection", float(lo), float(hi))


def signed(k, physical):
    n, s = 4**k, 2**k
    width = 2*k-1
    def bits(x):
        return tuple((x >> j) & 1 for j in range(width))
    def block(i):
        return sum(int((i >> (2*j)) & 3 != 0) for j in range(k))
    def swap(j):
        return sum((j >> i & 1) << (i ^ 1) for i in range(2*k))
    T = matrix(k, True)
    assert all(T[i][j]*s == raw(i, swap(j))*(-1)**(block(i)+block(j)+k)
               for i, j in product(range(n), repeat=2))
    a, b = 1/sqrt(n+2*s), 1/sqrt(2*(n+s))
    d = 2*(1-b/a)
    for mode in CASES:
        rows = source(width, mode)
        first = [r for r in rows if all(v <= width for v, bit in r)]
        second = [r for r in rows if all(v > width for v, bit in r)]
        f = [(-1)**bool(bad(first, bits(i)+(0,)*width)) for i in range(n)]
        g = [(-1)**bool(bad(second, (0,)*width+bits(j))) for j in range(n)]
        costs = original_scores(rows, mode, 2*width) if physical else None
        def sparse(sign):
            plus = [j for j in range(n) if sign[j] == 1]
            assert len(plus) <= 4
            z = [-1+2*sum(T[i][j] for j in plus) for i in range(n)]
            assert z == apply(T, sign)
            return z
        x, y = sparse(g), sparse(f)
        u, w = mean(f), mean(g)
        total = tap = accuracy = verified = pair = dropped = 0
        count = 0
        for i, j in product(range(n), repeat=2):
            z = bits(i)+bits(j)
            ok = not (costs[z] if costs else bad(rows, z))
            count += ok
            if T[i][j] < 0:
                continue
            l = a*(float(f[i]+y[j])-d*u)
            r = a*(float(g[j]+x[i])-d*w)
            for outcome in (1, -1):
                prob = (l+outcome*r)**2/(4*n)
                total += prob
                tap += prob*(outcome == 1)
                accuracy += prob*(outcome == f[i]*g[j])
                assert prob <= 25/n**2
                if ok:
                    assert f[i] == g[j] == 1
                    pair += prob
                    verified += prob*(outcome == 1)
                    dropped += (l*l+r*r)/(4*n)*(outcome == 1)
        assert count == 4*dict(one=1, both=2, none=0)[mode]
        assert abs(total-1) < 1e-9 and abs(tap-(1+float(inner(f, x))/n)/2) < 1e-9
        assert accuracy >= .75-1e-10
        assert abs(dropped*2-pair) < 1e-9
        print("signed", 2*width, mode, "accuracy, tap+, verified+, dephased+, uniform",
              *[round(v, 11) for v in (accuracy, tap, verified, dropped, count/n**2)], flush=True)


def main():
    raw_certificate()
    for k in (1, 2, 3):
        regular(k)
    for k in (2, 3, 4):
        signed(k, k == 2 and "--physical" in sys.argv)


if __name__ == "__main__":
    main()
