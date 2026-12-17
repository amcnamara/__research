"""One private early record, one post-measurement answer, same signed pair.

The reader's default maximizes the mean on the eight printed group columns
within the family of group masks. The alternative is uniformly drawn.
The two root-based questions differ only in how the retained state is made.
No earlier answer, branch flag or private coins are sent to the receiver.
"""

from collections import Counter
from fractions import Fraction as F
from math import log2
from unittest.mock import patch

import one_choice_from_a_retained_bin_after_the_public_coefficients as printed

NULL = 8


def laws(n, q, s):
    # A true record with probability q, a sham with probability s,
    # otherwise the special null. Move the sham records to null to flag.
    assert min(q, s, 1 - q - s) >= 0
    d = F(n) * q / (q + s)
    diag = d + s / (q + s)
    other = s / (q + s)
    price = (q + s / n) * log2(diag)
    if s:
        price += s * (n - 1) / n * log2(other)
    assert price <= q * log2(n) + 1e-12
    return diag, other, price


def entropy():
    diag, other, c = laws(16, F(1, 5), F(4, 5))
    assert (diag, other) == (4, F(4, 5))
    assert 0 < c < 0.5
    print("reference", diag, other, c)
    for k in (32, 256, 2048):
        n = 1 << (2 * k)
        # compare log likelihoods before evaluating a tiny weight
        t = 1 << (k - k.bit_length() // 2)
        q = F(1, t)
        sham = F(1, k)
        ell = log2(n // t)
        d = (n * q + sham) / (q + sham)
        b = sham / (q + sham)
        assert d <= n * k * q and b >= F(1, 2)
        assert (1 + sham / (n * q)) * log2(d.numerator) - (1 + sham / (n * q)) * log2(
            d.denominator
        ) <= ell + log2(k) + 1
        print("upper price / flagged", k, (ell + log2(k) + 1) / (2 * k))


def compare(labels, probes, keys, physical):
    # The sender retains an index computed from the actual old clauses.
    root = [printed.retain(C, probes) for C in keys]
    assert Counter(root) == {i: 4 for i in range(8)}

    # Physical changes are used only to check the readings after decisions.
    def read(a, w):
        return 1 - 2 * (sum(a >> i & 1 for i in physical[w]) % 2)

    signs = [[1 - 2 * printed.parity(a & x) for x in labels] for a in range(256)]
    default = min(range(256), key=lambda a: sum(signs[a]))
    u0 = -F(sum(signs[default]), 8)
    assert len(set(labels)) == 8 and all(labels)
    assert all(read(a, j) == signs[a][root[j]] for a in range(256) for j in range(32))
    print("physical defaults", default, u0, labels, flush=True)
    # For each candidate, the entire question is a byte. On null the
    # answer is zero. Otherwise the answer is one bit of that byte.
    by_type = Counter()
    net = Counter()
    fresh = Counter()
    for a in range(256):
        question = sum((sign < 0) << i for i, sign in enumerate(signs[a]))
        assert 0 <= question < 256
        for w, i in enumerate(root):
            for t in range(9):
                b = (question >> t) & 1
                m = (default, a)[b]
                kind = 0 if t == NULL else 1 if t == i else 2
                by_type[kind] += 1
                net[kind] += read(m, w)
                # Recenter at this report, even for accidental matches.
                fresh[kind] += sum(read(m, j) for j in range(32))
    total = 32 * 256
    assert by_type == {0: total, 1: total, 2: total * 7}
    A = [-F(net[i], by_type[i]) for i in range(3)]
    V = [A[i] + F(fresh[i], 32 * by_type[i]) for i in range(3)]
    assert A == [u0, (1 + u0) / 2, u0 / 2]
    assert V[0] == 0 and V[1] + 7 * V[2] == 0
    assert V[1] == F(7, 16)
    print("scores null, true, incorrect", A, V)
    for s in (F(0), F(1, 8), F(7, 8)):
        q = F(1, 8)
        d, b, c = laws(8, q, s)
        mass = [1 - q - s, q + s / 8, 7 * s / 8]
        assert mass[1] == d * (q + s) / 8 and mass[2] == b * 7 * (q + s) / 8
        U = sum(x * y for x, y in zip(mass, A))
        contrast = sum(x * y for x, y in zip(mass, V))
        assert U == u0 + ((q + s / 8) - (q + s) * u0) / 2 and contrast == F(7, 16) * q
        print("sham", s, "information", c, "U", U, "V", contrast)
    print("individual selections", sum(by_type.values()))
    # Two independent alternatives with a three-value answer.
    totals = Counter()
    for t, j in enumerate(labels):
        for a in range(256):
            for b in range(256):
                response = 1 if signs[a][t] < 0 else 2 if signs[b][t] < 0 else 0
                m = (default, a, b)[response]
                totals["true"] -= signs[m][t]
                totals["fresh"] += sum(signs[m])
    u = F(totals["true"], 8 * 256**2)
    v = u + F(totals["fresh"], 64 * 256**2)
    assert u == (3 + u0) / 4 and v == F(3, 4) * F(7, 8)
    singles = [1 << j for j in range(8)]
    target = [next(a for a in singles if a & j) for j in labels]
    assert all(read(target[i], w) == -1 for w, i in enumerate(root))
    centered = 1 + F(sum(sum(signs[a]) for a in target), 64)
    print("three reports on true", u, v, "individual group", centered)


if __name__ == "__main__":
    entropy()
    with patch.object(printed, "compare", compare):
        printed.main()
