"""Exact Fourier rows, nuisance elimination and seed-alignment controls."""
from collections import Counter
from fractions import Fraction as F
from random import Random


def dot(x,y):
    return (x&y).bit_count()%2


def row_law(table, n, m):
    # Independent forward simulation with work labels left orthogonal.
    outputs = Counter()
    for x in range(1 << n):
        for ell in range(1 << m):
            for c in (0,1):
                amplitudes = Counter()
                for (s,u),(y,r) in table.items():
                    amplitudes[y] += (-1)**(dot(s,x)^dot(u,ell)^(r*c))
                outputs[x,ell,c] = F(sum(a*a for a in amplitudes.values()), 2 << (2*(m+n)))
    assert sum(outputs.values()) == 1
    return outputs


def independent_spans(row_weights, steps):
    dp = {frozenset([0]): F(1)}
    for _ in range(steps):
        new = Counter()
        for span,p in dp.items():
            for row,q in row_weights.items():
                if q:
                    new[span | {v^row for v in span}] += p*q
        dp = new
    return dp


def check(seed):
    rng = Random(seed)
    n, m = 2, 2
    columns = [rng.randrange(1<<m) for _ in range(n)]
    w = rng.randrange(1<<n)
    Y = [rng.randrange(3) for _ in range(1<<m)]
    R = [rng.randrange(2) for _ in Y]
    if seed % 2 == 0:
        R = [v%2 for v in Y]
    model = {}
    for s in range(1<<n):
        translate = 0
        for j,a in enumerate(columns):
            if s>>j&1:
                translate ^= a
        for u in range(1<<m):
            t = u ^ translate
            model[s,u] = (Y[t], R[t]^dot(w,s))
    actual = model.copy()
    if seed % 3:
        key = (rng.randrange(1<<n),rng.randrange(1<<m))
        y,r = actual[key]
        actual[key] = (y+4,r^1)
    discrepancy = F(sum(model[k]!=v for k,v in actual.items()), len(model))
    prob = row_law(actual, n, m)
    good = Counter()
    for (x,ell,c),p in prob.items():
        expected = sum(dot(ell,a)<<j for j,a in enumerate(columns)) ^ (w if c else 0)
        if x == expected:
            good[ell | (c<<m)] += p
    assert sum(good.values()) >= 1-2*discrepancy
    base = [F(sum(Y[t]==Y[t^v] and R[t]!=R[t^v] for t in range(1<<m)),1<<m)
            for v in range(1<<m)]
    for v,z in enumerate(base):
        actual_moment = sum(p * (-1)**(dot(v,ell)^c) for (x,ell,c),p in prob.items())
        collisions = F(sum(y==actual[s,u^v][0] and r!=actual[s,u^v][1]
                           for (s,u),(y,r) in actual.items()),len(actual))
        assert actual_moment == collisions and collisions <= z+2*discrepancy
    steps = 8
    spans = independent_spans(good, steps)
    recovery = sum(p for span,p in spans.items() if (1<<m) in span)
    delta = 1-max(base)
    if delta > 0 and discrepancy <= delta/12:
        bound = (1-2*discrepancy)**steps * (1-(1<<m)*(1-delta/4)**steps)
        assert recovery >= bound
    return recovery


def equal_image():
    def linear(u):
        result = 0
        for i in (0,2):
            x,y = (u>>i)&1,(u>>(i+1))&1
            result |= (y | ((x^y)<<1))<<i
        return result
    words = range(16)
    assert sorted(map(linear, words)) == list(words)
    assert all(sum(x==linear(x^v) for x in words)==1 for v in words)
    # A genuine but unknown shift makes all direct Fourier pin equations valid.
    for h in words:
        entries = {(b,u):(linear(u^(h if b else 0)),0) for b in (0,1) for u in words}
        law = row_law(entries, 1, 4)
        assert all(not p or x == dot(h,ell) for (x,ell,_),p in law.items())


if __name__ == '__main__':
    examples = [check(j) for j in range(48)]
    equal_image()
    print("Exact and perturbed shears:", len(examples))
    print("Fourier collision comparisons and finite elimination laws:", 4*len(examples), len(examples))
    print("Equal-image alignments and separate hidden-shift controls:", 16, 16)
