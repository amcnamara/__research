"""Full negative-frequency bases on the right and wrong power readings.

Masks number two and three vary. The first is frozen, so every wire is
affine in this seed pair. We pool every occurrence on a given support
before taking signs. The tiny exhaustive lists only check the argument.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from random import Random

from choosing_one_masked_site_on_the_genuine_power_address import (
    arity, bake, reprint, valid,
)
from lifting_a_hidden_flat_in_the_address_sign_test import (
    dot, linear, solve, span, support, units,
)
from pricing_a_genuine_address_by_public_quadratic_derivatives import (
    address, early, late, source,
)


def underlying():
    # Every name appears in both polarities, and each in a first or
    # second slot. Only the payload 9 can satisfy both triplets.
    original = []
    for first in (1, 4):
        for wrong in range(8):
            if wrong == 1:
                continue
            row = tuple((first+j)*(-1 if (wrong >> j) & 1 else 1) for j in range(3))
            original.extend(row[j:] + row[:j] for j in range(3))
    return tuple(original)


def pooled(clauses):
    # Return eight times each coefficient in the number of violations.
    c = Counter()
    for row in clauses:
        masks = [1 << (abs(t)-1) for t in row]
        neg = sum(1 << j for j, t in enumerate(row) if t < 0)
        for a in range(8):
            c[linear(masks, a)] += 1-2*dot(neg, a)
    return {a: v for a, v in c.items() if v and a}


def walsh(row):
    l = 1
    while l < len(row):
        for base in range(0, len(row), 2*l):
            for j in range(base, base+l):
                x, y = row[j], row[j+l]
                row[j], row[j+l] = x+y, x-y
        l *= 2
    return {i: v for i, v in enumerate(row) if v}


def laws(n, old, fixed):
    length = n+1
    size = 1 << (2*length)
    mask = (1 << length) - 1

    def rows(q):
        return fixed, q & mask, q >> length

    def word(x, q):
        return bake(n, old, rows(q), x)

    def clauses(q):
        return reprint(n, old, rows(q))[1]

    count = arity(n, len(old))
    # The coefficient tables are affine over the reals as functions of
    # each use/copy decision and the end bit. Fill exactly by changing
    # those gates, keeping the fixed block common.
    start = clauses(0)
    initial = pooled(start)
    variations = []
    block_start = 8*len(old)+4*(n+2)
    for a in range(2):
        end = block_start + 4*(n+2)
        for j in range(n+2):
            lo = block_start + 4*j
            sel = ((1 << (j+1)) if j < n else (mask ^ 1) if j == n else 1)
            sel <<= a*length
            change = clauses(sel & -sel)
            before, after = pooled(start[lo:lo+4]), pooled(change[lo:lo+4])
            delta = Counter(after)
            delta.subtract(before)
            variations.append((sel, delta))
        block_start = end
    assert block_start == len(start)
    spectrum = defaultdict(Counter)
    for index, c in initial.items():
        spectrum[index][0] = size*c
    for sel, delta in variations:
        for index, c in delta.items():
            spectrum[index][0] += size//2 * c
            spectrum[index][sel] -= size//2 * c
    tables = {a: {p: v for p, v in c.items() if v} for a, c in spectrum.items() if any(c.values())}

    def direct(q):
        result = Counter(initial)
        for sel, delta in variations:
            if dot(sel, q):
                result.update(delta)
        assert {a: v for a, v in result.items() if v} == pooled(clauses(q))
    for q in [0, size-1, *units(2*length)]:
        direct(q)
    if n == 3:
        # At three payload names independently evaluate the full print
        # at every setting and compare point by point before transform.
        raw = [pooled(clauses(q)) for q in range(size)]
        all_rows = set().union(*(c.keys() for c in raw))
        assert {a: walsh([c.get(a, 0) for c in raw]) for a in all_rows} == tables
    return word, count, tables


def rank_check(n, old, fixed):
    word, N, tables = laws(n, old, fixed)
    k = 2*(n+1)
    unit = units(k)
    # Check signs only after pooling and transforming. Use a heavy
    # threshold 1/(4 * number of supports) in the unscaled energy.
    size = 1 << k
    lifted, ranks = [], Counter()
    candidates = [a ^ (p << N) ^ ((v > 0) << (k+N))
                  for a, row in tables.items() for p, v in row.items()
                  if 4*len(tables)*abs(v) >= 8*size]
    hull = span(candidates)
    for x in range(1 << n):
        zero = word(x, 0)
        coeff = [word(x, u) ^ zero for u in unit]
        checks = range(size) if n == 3 else [0, size-1, 372, 555]
        for sample in checks:
            assert word(x, sample) == zero ^ linear(coeff, sample)
        labels, tagged = [], []
        for a, row in tables.items():
            p = sum(dot(a, d) << i for i, d in enumerate(coeff))
            sign = dot(a, zero)
            corr = (1 - 2*sign)*row.get(p, 0)
            if 4*len(tables)*(-corr) >= 8*size:
                labels.append(a)
                tagged.append(a ^ (p << N) ^ (sign << (k+N)))
        dim = len(span(labels))
        ranks[dim] += 1
        assert dim == len(span(tagged)) == N
        assert not span(tagged, hull)
        lifted.extend(tagged)
    print("masked", n, "supports", len(tables), "candidates", len(candidates),
          "ranks", sorted(ranks.items()), "union", len(span(lifted)),
          "hull", len(hull), "of", k+N+1, flush=True)


def singleton():
    # Every word bit observed on its own rank-one channel. Even the sum
    # in any single local support has rank one. Require no guessed basis.
    n, target = 20, 734249
    seen = []
    for i in range(n):
        row = [0, 0]
        # Eight times the unary violation, pooled over padding signs.
        for q in range(2):
            sign = q*((target >> i) & 1)
            row[q] = -4*(1 - 2*sign)
        for p, v in walsh(row).items():
            assert v == -8
            seen.append((1 << i, p))
    got, free = solve(n, seen)
    assert not free and got == target
    print("disjoint labels", n, "one channel per bit", got)


def physical():
    n, old = 6, underlying()
    word = 9
    assert [x for x in range(1 << n) if valid(old, x)] == [word]
    rank_check(3, old[:21], 6)
    rank_check(n, old, 6)
    rng = Random(51)
    masks = [[rng.getrandbits(n+1) for _ in range(5)] for _ in range(5)]
    total = [linear(h, 31) for h in masks]
    counts = Counter(address(x, total) for x in range(1 << n))
    assert len(counts) == 32 and set(counts.values()) == {2}
    clauses, active, val, endpoint = source(n, word, [], [], masks, early.PAD)
    shift = 8+early.B
    for c in old:
        row = tuple(t + (shift if t > 0 else -shift) for t in c)
        assert any(early.bit(active, t) for t in row)
        clauses.append(row)
    gen = clauses, active, val, endpoint
    circuit, actual = next(z for seed in range(400, 500)
                           if (z := late.circuit(seed, source=lambda: gen)))
    size, body = circuit.full()
    perm, printed = late.rename(size, body, Random(849))
    first, second = (late.relabel(w, perm) for w in circuit.pair(actual))
    assert late.satisfied(printed, first, second)
    loops = [abs(perm[circuit.tags[i, i]]) for i in range(8)]
    live = late.packed(first ^ second, loops)
    assert val == address(word, total)
    assert live == late.chord(late.high(late.H, late.X[val & 7]))
    assert counts[val] == 2
    print("signed clauses", len(printed), "names", size, "real", val,
          "retained", counts[val], "fresh", Fraction(sum(counts.values()), 32))


if __name__ == "__main__":
    singleton()
    physical()
