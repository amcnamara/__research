"""Power fingerprints and a two-character challenge on the old source.

Only the reduction sees the generator data.  The signed positive control
has extra redundant ternaries chosen to give a particular pair of masks.
It is not an algorithm for selecting such masks on arbitrary old inputs.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

import checking_eight_equal_gains_on_the_signed_public_diagonal as late
import reading_a_free_suffix_after_the_hidden_odd_powers as early


def bit(x, i):
    return (x >> i) & 1


def phase(a):
    return 1 - (2 * (a & 1))


def answer(x, p):
    return phase((x & p).bit_count())


def rank(columns):
    pivots = {}
    for word in columns:
        while word:
            i = word.bit_length()
            if i in pivots:
                word ^= pivots[i]
            else:
                pivots[i] = word
                break
    return len(pivots)


def multiply(x, y, f):
    n = f.bit_length() - 1
    total = 0
    while y:
        if y & 1:
            total ^= x
        y >>= 1
        x <<= 1
        if x >> n:
            x ^= f
    return total


def columns(dimensions, size):
    powers = [1] * len(dimensions)
    for _ in range(size):
        col = pos = 0
        for j, (f, t) in enumerate(dimensions):
            col |= powers[j] << pos
            pos += f.bit_length() - 1
            powers[j] = multiply(powers[j], t, f)
        yield col


def first_absent(rows, target):
    # An annihilator of a column formed from one start and a subset
    # of its tails exists iff every block avoids a one then all zeros.
    for w in range(1, 1 << target):
        parts = []
        for row in rows:
            for j in range(1 << (len(row) - 1)):
                y = row[0]
                for i, z in enumerate(row[1:]):
                    if bit(j, i):
                        y ^= z
                if answer(y, w) == 1:
                    parts.append(y)
                    break
            else:
                break
        if len(parts) == len(rows):
            assert rank(parts) < target
            return w, rank(parts)
    return None


def powers():
    cases = [
        # degrees 2 and 3, also a nonprimitive point of degree 4
        ([(7, 2), (11, 2)], 5, 2, 2, 15),
        ([(19, 8)], 4, 2, 2, 10),
        ([(19, 2)], 4, 4, 3, 14),
        ([(19, 8)], 4, 4, 3, 14),
    ]
    for dims, r, step, width, bound in cases:
        cols = list(columns(dims, step * bound))
        assert rank(cols) == r
        blocks = [cols[i : i + width] for i in range(0, len(cols), step)]
        bad = first_absent(blocks, r)
        if dims == [(19, 8)] and width == 3:
            assert bad
        else:
            assert not bad
        print("powers", dims, "used", width, "annihilator and rank", bad)


def literal(word, signed_name):
    return bit(word, abs(signed_name) - 1) ^ int(signed_name < 0)


# In each triple (a,b,c), the values of a,b,c specify the *failing*
# predicate, so their literal complements are what is printed.
ACTIVATIONS = [(1, 4, 2), (-1, -4, 2), (1, 4, 3)]
SAT_TARGET = 9


def pin_failures():
    for i in range(1, 5):
        pos = i if not bit(SAT_TARGET, i - 1) else -i
        rest = [j for j in range(1, 5) if i != j][:2]
        for a, b in product((-1, 1), repeat=2):
            yield pos, a * rest[0], b * rest[1]


def flat():
    old = list(pin_failures()) + ACTIVATIONS
    cols = list(columns([(7, 2), (11, 2)], 2 * len(old)))
    assert [x for x in range(16) if not any(
        all(literal(x, t) for t in clause) for clause in old
    )] == [SAT_TARGET]
    for x in range(16):
        hist = Counter({0: 1})
        for j, cl in enumerate(old):
            a, b, c = [literal(x, t) for t in cl]
            new = Counter()
            for e, count in hist.items():
                for w in (0, 1):
                    new[e ^ (cols[2*j] * (w ^ (a & b))) ^ (cols[2*j+1] * w * c)] += count
            hist = new
        assert len(hist) == 32 and set(hist.values()) == {1 << (len(old) - 5)}
    print("old inputs", 16, "joint cells", len(hist), "per old per cell", hist[0])


def probe(p, which):
    # Sum over the old y and the two relevant virtual auxiliaries.
    # Take both syndrome bits on the first activation and only the
    # second one on the last activation. All unused w's average out.
    total = 0
    for y, w, z in product(range(16), range(2), range(2)):
        a, b, c = [literal(y, t) for t in ACTIVATIONS[which]]
        h = literal(y, ACTIVATIONS[2][2])
        total += answer(y, p) * phase((w ^ (a & b)) ^ (w & c) ^ (z & h))
    assert abs(total) == 8
    return total // 8


def determine(row):
    p = row >> 1
    return int(phase(row) * probe(p, 0) * probe(p, 1) < 0)


def forced():
    scores = [0, 0, 0]
    for p in range(16):
        a, b = (probe(p, j) for j in (0, 1))
        scores[0] += a * answer(SAT_TARGET, p)
        scores[1] += b * answer(SAT_TARGET, p)
        scores[2] += a * b * answer(SAT_TARGET, p)
    assert scores == [0, 0, 16]
    print("parity correlations", *(Fraction(z, 16) for z in scores))


def source():
    clauses, true, val, m = early.make_source()
    start = 9 + early.B
    for cl in ACTIVATIONS:
        row = tuple(-t - start + 1 if t > 0 else -t + start - 1 for t in cl)
        assert any(early.bit(true, t) for t in row)
        clauses.append(row)
    return clauses, true, val, m


def signed():
    # The probe takes rows, not the genuine aggregate or assignment.
    rng = Random(504)
    aggregate = []
    for _ in range(5):
        coeff = 0
        for _ in range(5):
            coeff ^= rng.randrange(32)
        aggregate.append(coeff)
    prediction = sum(determine(p) << i for i, p in enumerate(aggregate))
    F, true = next(pair for seed in range(400, 500)
                   if (pair := late.circuit(seed, source=source)))
    n, clauses = F.full()
    perm, scram = late.rename(n, clauses, Random(847))
    u, v = [late.relabel(y, perm) for y in F.pair(true)]
    assert late.satisfied(scram, u, v)
    changes = [late.chord(late.high(late.H, x)) for x in late.X]
    loops = [abs(perm[F.tags[i, i]]) for i in range(8)]
    real = late.packed(u ^ v, loops)
    assert prediction == source()[2] and real == changes[prediction & 7]
    # Choose a parity uniformly subject to separation at predicted root.
    masks = [p for p in range(256) if answer(changes[prediction & 7], p) == -1]
    assert len(masks) == 128

    def gain(d):
        return Fraction(sum(answer(d, p) == -1 for p in masks), len(masks))

    rates = [gain(changes[a & 7]) for a in range(32)]
    assert gain(real) == 1 and sum(rates) / 32 == Fraction(9, 16)
    print("signed", n, len(scram), "address", prediction, "real", gain(real),
          "fresh", sum(rates) / 32)


if __name__ == "__main__":
    powers()
    flat()
    forced()
    signed()
