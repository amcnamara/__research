"""Small exact tests of the shifted comparison, then a signed list decoder.

The two-row probe uses short XOR chains and a toy array. The decoder gets
an intentionally supplied biased reply on a proper pinned source. Neither
test implements a reader that supplies such bias on the hard family.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random


def bit(a, i):
    return (a >> i) & 1


def parity(a):
    return a.bit_count() & 1


def sign(a):
    return 1 - 2 * (a & 1)


def row(q, i):
    return q[2 * i] ^ q[2 * i + 1]


def aggregate(q, x):
    return sum(parity(row(q, i) & x) << i for i in range(2))


def shift(q, reserve, a, p):
    out = list(q)
    for i, j in enumerate(reserve):
        if bit(a, i):
            out[2 * i + j] ^= p
    return tuple(out)


def reader(q, tape):
    # All four printed shares can affect both the parity and the taps.
    u = sum(v << (2 * i) for i, v in enumerate(q))
    v = ((u + 67 * tape) * 113 + 7) % 263
    # kind 0 is an old bit, 1 is a partial answer XOR, 2/3 a private
    # prefix / answer copy. One extra array site enters the correction.
    return v % 4, bit(v, 2), bit(v, 3), (v >> 4) % 8, bit(v, 7)


def private(kind):
    return kind in (2, 3)


def tap(q, x, cut):
    kind, i, j = cut[:3]
    if kind == 0:
        return bit(x, 1)
    if kind == 1:
        return parity(q[2 * i] & x)
    return parity(q[2 * i + j] & x & (1 if kind == 2 else 3))


def score(cut, z, t):
    if z == 3:
        return 0
    diff = (3, 5, 6)[z]
    return sign(parity(cut[3] & diff) ^ (t & bit(diff, cut[4])))


def eligible(cut, reserve):
    return not private(cut[0]) or reserve[cut[1]] != cut[2]


def prefix_change(cut, reserve, a):
    kind, i = cut[:2]
    return int(kind == 1 and reserve[i] == 0 and bit(a, i))


def exact():
    # Condition on the ACTUAL printed q. For every p,a and reservation
    # the base has exactly one preimage. Compare both complete sums.
    totals = Counter()
    x = 3
    for q, tape in product(product(range(4), repeat=4), range(2)):
        cut = reader(q, tape)
        real = aggregate(q, x)
        h = tap(q, x, cut)
        truth = score(cut, real, h)
        fake = 0
        count = 0
        values = [0] * 3
        for reserve, a in product(product(range(2), repeat=2), range(4)):
            if not eligible(cut, reserve):
                continue
            mult = 2 if private(cut[0]) else 1
            d = prefix_change(cut, reserve, a)
            other = score(cut, real ^ a, h ^ d)
            fake += other
            count += 1
            for p in range(4):
                base = shift(q, reserve, a, p)
                guess = aggregate(base, x)
                g = tap(base, x, cut)
                b = parity(x & p)
                assert shift(base, reserve, a, p) == q
                assert guess ^ (a * b) == real and (g ^ (d * b)) == h
                s0 = score(cut, guess, g)
                s1 = score(cut, guess ^ a, g ^ d)
                assert sign(b) * (s0 - s1) == truth - other
                values[0] += mult * sign(b) * (s0 - s1)
                values[1] += sign(b) * (s0 - s1)
                values[2] += mult * sign(b) * (s0 - score(cut, guess ^ a, g))
                totals["path"] += 1
        # Total over all choices, counting misses as exact zero.
        assert values[0] == 64 * (truth - Fraction(fake, count))
        for name, v in zip(("paid", "unweighted", "frozen_prefix"), values):
            totals[name] += v
            totals[name + "_errors"] += (v != values[0])
        # Walsh comparator with a fully public score. Average over all
        # nonzero masks, after restoring the challenged row.
        law = [score(cut, z, tape) for z in range(4)]
        walsh = 0
        for u, z in product(range(1, 4), range(4)):
            p = (row(q, 0) if u & 1 else 0) ^ (row(q, 1) if u & 2 else 0)
            walsh += sign(parity(x & p) ^ parity(z & u)) * law[z]
        assert walsh == 4 * law[real] - sum(law)
        totals["walsh"] += walsh
    print("legal paths", totals["path"], "Walsh gap", Fraction(totals["walsh"], 4 * 512))
    for name in ("paid", "unweighted", "frozen_prefix"):
        print(name, Fraction(totals[name], 64 * 512), "failed prints", totals[name + "_errors"])
    assert totals["paid"] and totals["paid_errors"] == 0
    assert all(totals[name] != totals["paid"] for name in ("unweighted", "frozen_prefix"))


def subset_sums(rows):
    out = [0]
    for p in rows:
        out += [u ^ p for u in out]
    return out[1:]


def transform(a):
    """Unnormalized real Walsh transform, in place."""
    step = 1
    while step < len(a):
        for i in range(0, len(a), 2 * step):
            for j in range(i, i + step):
                a[j], a[j + step] = a[j] + a[j + step], a[j] - a[j + step]
        step *= 2
    return a

def signed_vectors(rows, sample, k):
    out = [[0] * (len(rows) + 1) for _ in range(k)]
    for j, p in enumerate(rows, 1):
        label, value = sample(p)
        out[label][j] = value
    return [transform(a) for a in out]


def forbidden(x, v):
    # Only x can survive, because each disjoint triple has seven clauses.
    return [(i, f) for i in range(1, v, 3) for f in range(8) if f != (x >> i) & 7]


def decode(seed, x, negative):
    rng = Random(seed)
    v = 13
    checks = forbidden(x, v)
    if negative:
        checks.append((1, (x >> 1) & 7))

    def valid(candidate):
        return candidate & 1 and all((candidate >> i) & 7 != f for i, f in checks)

    # Supply a score with hidden label signs. Exactly zero scalar
    # correlation, as orientation is a separate equiprobable label bit.
    k, calls = 8, 0

    def oracle(p):
        nonlocal calls
        calls += 1
        label = 2 * min(rng.randrange(8), 3) + rng.randrange(2)
        flip = int(rng.randrange(8) == 0)
        return label, sign(parity(x & p) ^ label ^ flip)

    # The exact l1 signal is 3/4. All subsequent guesses made off line.
    pilot = Counter(oracle(rng.getrandbits(v))[0] for _ in range(k))
    d = [1 + pilot[l] for l in range(k)]
    copies = 1
    for value in d:
        copies *= value
    left, right = 128, 32
    anchor = subset_sums([rng.getrandbits(v) for _ in range(7)])
    moving = subset_sums([rng.getrandbits(v) for _ in range(5)])
    vectors = signed_vectors(anchor, oracle, k)
    weights = [[a * (copies // d[l]) for l, a in enumerate(line)]
               for line in zip(*vectors)]

    def predict(z):
        vary = signed_vectors([q ^ z for q in moving], oracle, k)
        return [sum(row[i] * col[i] for i in range(k)) < 0
                for row in weights for col in zip(*vary)]

    guesses = [0] * (left * right)
    for i in range(v):
        totals = [0] * len(guesses)
        for _ in range(5):
            z = rng.getrandbits(v)
            for j, (a, b) in enumerate(zip(predict(z), predict(z ^ (1 << i)))):
                totals[j] += a ^ b
        for j, t in enumerate(totals):
            guesses[j] |= int(t >= 3) << i
    def true_index(rows):
        return sum(parity(x & rows[(1 << i) - 1]) << i
                   for i in range(len(rows).bit_length()))

    assert guesses[right * true_index(anchor) + true_index(moving)] == x
    assert calls == k + left - 1 + v * 10 * (right - 1)
    survivors = {candidate for candidate in guesses if valid(candidate)}
    assert survivors == (set() if negative else {x})
    print("negative", negative, "oracle calls", calls, "guesses", len(guesses),
          "verified", sorted(survivors))


if __name__ == "__main__":
    exact()
    for wrong in (False, True):
        decode(3033, 7301, wrong)
