"""Actual public mask columns with separate access to an old binary store.

The print is reduced. Its old formula is the special odd-parity Steiner system.
Run with --signed to include clause construction, shuffle, full verification.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from unittest.mock import patch

from one_answer_after_the_public_power_coordinates_are_chosen import flip, groups
from the_exterior_keeps_a_short_table_but_hides_its_row import (
    incidence,
    key,
    late,
    old,
    parity,
    read,
)


def gram(v):
    return sum(
        ((v >> i) & (v >> j) & 1) << t
        for t, (i, j) in enumerate((i, j) for i in range(8) for j in range(i, 8))
    )


def weight(v, d):
    a, b, r = (v & d).bit_count(), (v & ~d).bit_count(), d.bit_count()
    return r + a * (a - 1) // 2 + (r - a) * (r - a - 1) // 2 + r * b


def weight_test():
    for d in range(1, 256):
        low = 80
        for v in range(256):
            w = (gram(v) ^ gram(v ^ d)).bit_count()
            assert w == weight(v, d)
            low = min(low, w)
        r = d.bit_count()
        assert low == ((r + 1) ** 2) // 4
    print(
        "8 latent sites, all",
        255 * 256,
        "nonzero increments and initializations",
        flush=True,
    )


def code(width):
    # One cell per nonempty parity on each disjoint block.
    return [
        q << j for j in range(0, 37, width) for q in range(1, 1 << min(width, 37 - j))
    ]


def encode(clauses, rows):
    # No row, question, code index, or user of the store is sent a free old word.
    # This preprocessor reads the 222 clauses before the measurement rows.
    x = old.restore(clauses)
    return tuple(parity(x & r) for r in rows)


def plan(p, rows, width):
    dictionary = {r: i for i, r in enumerate(rows)}
    parts = [p & (((1 << width) - 1) << i) for i in range(0, 37, width)]
    probes = [dictionary[r] for r in parts if r]
    assert sum(rows[i] for i in probes) == p
    return probes


def column(active, j, base, probes, store):
    """One physical output position, with only its own reads charged here."""
    answer = base
    if j in active:
        i = active.index(j)
        for cell in probes[i :: len(active)]:
            answer ^= store[cell]
        return answer, len(probes[i :: len(active)])
    return answer, 0


def signal(vectors, owner_basis, B, queries, clauses, width):
    codec = code(width)
    stores = [encode(c, codec) for c in clauses]
    targets = {}
    for j, d in enumerate(vectors):
        targets.setdefault(d, j)
    true = [0] * 32
    fake = [0] * 32
    maximum = 0
    for u in range(8):
        q = 0
        for i in key.bits(u):
            q ^= queries[i]
        p = 0
        for i in key.bits(q):
            p ^= B[i]
        addresses = plan(p, codec, width)
        for target, j in targets.items():
            active = list(key.bits(target))
            pivot = active[0]
            # Each free random mask bit toggles j' and, for j' in
            # the target, the pivot. On every different column this
            # leaves a fair independent bit in the output parity.
            free = [
                (1 << i) ^ ((1 << pivot) if i in active else 0)
                for i in range(len(owner_basis))
                if i != pivot
            ]
            for v in vectors:
                assert any(parity(v & c) for c in free) == (v != target)
            for real, store in enumerate(stores):
                bits = [
                    column(
                        active,
                        i,
                        (1 ^ parity(q & j)) if i == pivot else 0,
                        addresses,
                        store,
                    )
                    for i in range(len(owner_basis))
                ]
                maximum = max(maximum, max(n for _, n in bits))
                assert sum(n for _, n in bits) == len(addresses)
                mask = sum(bit << i for i, (bit, _) in enumerate(bits))
                sign = 2 * parity(mask & target) - 1
                assert sign == 1 - 2 * parity(q & (j ^ real))
                if vectors[real] == target:
                    true[real] += sign
                fake[real] += sign * vectors.count(target)
    assert set(true) == {8} and set(fake) == {32}
    live = F(1, 2) + F(true[0], 2 * 32 * 8)
    matched = F(1, 2) + F(fake[0], 2 * 32 * 8 * 32)
    assert (live, matched) == (F(33, 64), F(257, 512))
    print(
        "store",
        len(codec),
        "peak probes",
        maximum,
        "true",
        live,
        "matched",
        matched,
        "gap",
        live - matched,
        flush=True,
    )
    return maximum


def overlap(vectors, B, queries):
    # Average over all 2^37 old flips by conditioning on the key.
    bank = {0: 0}
    for i, b in enumerate(B):
        bank.update({p ^ b: q ^ (1 << i) for p, q in bank.items()})
    assert len(bank) == 32
    minimum = min(p.bit_count() for p in bank if p)
    targets = {}
    for k, v in enumerate(vectors):
        targets.setdefault(v, k)
    paid = Counter()
    same_score = 0
    best = F(0)
    for u in range(8):
        q = 0
        for i in key.bits(u):
            q ^= queries[i]
        p = next(m for m, c in bank.items() if c == q)
        addresses = list(key.bits(p))
        for d, j in targets.items():
            w = d.bit_count()
            pieces = [addresses[i::w] for i in range(w)]
            copies = [addresses[: len(part)] for part in pieces]
            assert [len(a) for a in pieces] == [len(a) for a in copies]
            spread = sum(1 << c for part in pieces for c in part)
            assert spread == p
            repeated = 0
            for part in copies:
                repeated ^= sum(1 << c for c in part)
            distinct = len(set().union(*map(set, pieces)))
            reused = len(set().union(*map(set, copies)))
            assert distinct == len(addresses) and reused == max(map(len, pieces))
            assert distinct <= w * reused and reused < minimum
            paid[distinct, reused] += 1
            if reused:
                best = max(best, F(distinct, reused))
            # Any nonzero repeated effective row is independent of the key.
            # If it cancels, the parity is completely independent of x.
            assert not repeated or repeated not in bank
            if repeated in bank:
                for real in range(32):
                    sign = 1 - 2 * parity((q & j) ^ (bank[repeated] & real))
                    same_score += sign * (32 * (vectors[real] == d) - vectors.count(d))
    assert same_score == 0
    print(
        "repeated signed gap",
        same_score,
        "key distance",
        minimum,
        "distinct vs repeated",
        dict(sorted(paid.items())),
        "max ratio",
        best,
        flush=True,
    )


def signed(constant):
    C, x = old.plant(0)
    data = old.source(C, x, 713)
    protected = late.Protected

    def construct(n, rows, d, R, polys, field, schedule):
        if constant:
            # First root has diagonal change 197. 5 is a two-site subset.
            polys[:8] = [[(5 >> i) & 1, 0, 0] for i in range(8)]
        return protected(n, rows, d, R, polys, field, schedule)

    with patch.object(late, "PAD", old.PAD), patch.object(late, "Protected", construct):
        circuit, w = late.circuit(400, source=lambda: data)
    histogram = Counter()
    for z, y in product(late.X, range(4)):
        v, t, _ = circuit.direct(circuit.raw(z | (y << 6)))
        v, t = (sum(bit << i for i, bit in enumerate(bits)) for bits in (v, t))
        assert weight(v, v ^ t) == (gram(v) ^ gram(t)).bit_count()
        histogram[weight(v, v ^ t)] += 1
    n, rows = circuit.full()
    expected = circuit.pair(w)
    del circuit
    permutation, R = late.rename(n, rows, Random(847))
    del rows
    print("constant", constant, "signed", n, len(R), "changes", histogram, flush=True)
    # Only the final signed input and arity enter here.
    names, B, clauses, diff = read(n, R)
    sites = sorted(diff)
    vectors = [
        sum((diff[t] >> j & 1) << i for i, t in enumerate(sites)) for j in range(32)
    ]
    loops = incidence(n, R)
    values = [
        sum((diff[t] >> j & 1) << i for i, t in enumerate(loops)) for j in range(32)
    ]
    queries, index, _ = groups(values, B)
    assert Counter(d.bit_count() for d in vectors) == histogram
    assert all(
        i == j or a != b for i, a in zip(index, vectors) for j, b in zip(index, vectors)
    )
    a, b = [late.relabel(i, permutation) for i in expected]
    assert late.satisfied(R, a, b)
    original = old.restore(clauses)
    assert key.key(original, B) < 32 and len(clauses) == 222
    assert sum(((a >> (t - 1)) & 1) << i for i, t in enumerate(names)) == original
    assert a ^ b == sum(
        1 << (sites[i] - 1) for i in key.bits(vectors[key.key(original, B)])
    )
    packed = key.right_inverse(names, B)
    changes = []
    for j in range(32):
        v = sum((packed[t] >> j & 1) << i for i, t in enumerate(names))
        adjusted = flip(clauses, v ^ original)
        assert key.key(v, B) == j and old.restore(adjusted) == v
        assert all(any(old.early.bit(v, l) for l in c) for c in adjusted)
        changes.append(adjusted)
    print(
        "distinct", len(set(vectors)), "of 32", "active sites", len(sites), flush=True
    )
    overlap(vectors, B, queries)
    for width in (1, 3, 7):
        signal(vectors, sites, B, queries, changes, width)


if __name__ == "__main__":
    import sys

    weight_test()
    if "--signed" in sys.argv:
        for constant in (True, False):
            signed(constant)
