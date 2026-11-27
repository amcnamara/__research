"""Check forward experiments with classical mask tables and a shared displacement."""

from collections import Counter
from fractions import Fraction as F
from itertools import product


def sign(mask, word):
    return (-1)**((mask & word).bit_count() % 2)


def check_effects(d, k):
    f = [F(0)]*d
    a = [F(0)]*d
    pairs = [(i, j) for i in range(k) for j in range(k) if i != j]
    for rows in product(range(d), repeat=k):
        # I/4 + |v><v|/2 with phases in {1,i,-1,-i}.
        exponents = [(sum(rows)*(j+1) + (rows[j] & (j+1))) % 4 for j in range(k)]
        real = [[F((1, 0, -1, 0)[(exponents[i]-exponents[j]) % 4], 2*k)
                 + F(int(i == j), 4) for j in range(k)] for i in range(k)]
        for i, j in pairs:
            s = rows[i] ^ rows[j]
            probabilities = [(real[i][i]+real[j][j])/2 + (-1)**b*real[i][j] for b in (0, 1)]
            assert all(0 <= p <= 1 for p in probabilities)
            if s:
                f[s] += (probabilities[0]-probabilities[1])/(2*len(pairs)*d**(k-1))
        for x in range(d):
            acceptance = sum(real[i][j]*sign(rows[i]^rows[j], x)
                             for i in range(k) for j in range(k))/k
            baseline = sum(real[i][j] for i in range(k) for j in range(k)
                           if rows[i] == rows[j])/k
            a[x] += (acceptance-baseline)/d**k
    walsh = [sum(v*sign(x, s) for s,v in enumerate(f))/d for x in range(d)]
    assert [v*(k-1) for v in walsh] == a
    shifts = [sum(f[s]*f[s^h] for s in range(d))/d for h in range(d)]
    assert shifts == [sum(v*v*sign(x, h) for x,v in enumerate(walsh)) for h in range(d)]
    # Score simultaneous passes on the same Fourier word.
    count = 0
    for m, n in product(range(1,d), repeat=2):
        for v, w in product((0, 1), repeat=2):
            passed = [int((x&m).bit_count() % 2 == v and (x&n).bit_count() % 2 == w)
                      for x in range(d)]
            coefficients = [sum(p*sign(h, x) for x,p in enumerate(passed))/F(d) for h in range(d)]
            assert sum(c*z for c,z in zip(coefficients,shifts)) == sum(p*z*z for p,z in zip(passed,walsh))
            count += 1
    return len(pairs)*d**k, count


def affine_masks():
    # GF(4) in the binary polynomial basis with x^2=x+1.
    columns = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    k = len(columns)
    d = 4
    original = [F(0)]*d
    offset_means = [F(0)]*d
    output_lower = [F(0)]*d
    tested = 0

    def entries(rows):
        # Real off-diagonal entries of the planted sign projector, with R-dependent flip.
        v = [sign(row, 1) * (-1 if i == 1 and rows[0] == rows[3] else 1)
             for i,row in enumerate(rows)]
        return {(i,j): F(v[i]*v[j], k) for i in range(k) for j in range(k) if i != j}

    for rows in product(range(d), repeat=k):
        for (i,j),value in entries(rows).items():
            s = rows[i]^rows[j]
            if s:
                for x in range(d):
                    original[x] += sign(s,x)*value/(k*d**k)
    for offsets in product(range(d), repeat=k):
        amplitudes = [Counter() for _ in range(d)]
        for u in range(d):
            rows = [b ^ slopes[u] for b,slopes in zip(offsets,columns)]
            for (i,j),value in entries(rows).items():
                s = rows[i]^rows[j]
                if s:
                    for x in range(d):
                        amplitudes[x][i,j] += sign(s,x)*value/d
        for i in range(k):
            for j in range(i):
                assert len({offsets[i]^offsets[j]^columns[i][u]^columns[j][u] for u in range(d)}) == d
        for x,h in enumerate(amplitudes):
            score = sum(h.values())/k
            probability = sum(4*entry**2 for entry in h.values())/k
            assert probability >= 4*score**2/(k-1)
            offset_means[x] += score/d**k
            output_lower[x] += probability/d**k
            tested += 1
    assert offset_means == original
    assert all(p >= 4*c*c/(k-1) for p,c in zip(output_lower,original))
    return tested


def check_hidden_labels():
    d = 8
    passive = compared = 0
    tables = [(0,)+bits for bits in product((-1, 1), repeat=d//2-1)]
    for g in tables:
        for u in (0, 1):
            values = [g[s//2] * (-1)**(u*(s%2)) for s in range(d)]
            for x in range(d):
                coefficient = F(sum(v*sign(x,s) for s,v in enumerate(values)), 2*d)
                if x % 2 != u:
                    assert coefficient == 0
                compared += 1
            assert all(values[2*z]*values[2*z+1] == (-1)**u for z in range(1,d//2))
    for observed in product(range(d), repeat=3):
        suffixes = [s//2 for s in observed if s//2]
        if len(set(suffixes)) != len(suffixes):
            continue
        records = [Counter(tuple(g[s//2] * (-1)**(u*(s%2)) for s in observed) for g in tables)
                   for u in (0, 1)]
        assert records[0] == records[1]
        passive += 1
    return compared, passive


if __name__ == "__main__":
    experiments = checks = 0
    for d,k in ((4, 2), (4, 3), (8, 2)):
        exp, terms = check_effects(d,k)
        experiments += exp
        checks += terms
    print("Forward pair effects, two-check moments, hidden coefficients, passive laws:",
          experiments, checks, *check_hidden_labels())
    print("Single coherent seed, offset-conditioned probabilities:", affine_masks())
