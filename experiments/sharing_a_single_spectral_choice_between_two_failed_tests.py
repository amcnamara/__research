"""Which quadratic prices can be changed into a common diagonal vote?

The signed replay uses only eight roots. The 64 visible patterns in
the incidence obstruction are a separate algebraic test.
"""

from collections import Counter
from itertools import permutations, product
from random import Random
from unittest.mock import patch

from a_reply_on_one_of_the_affine_rows_in_the_signed_table import (
    get_tables,
    key,
    late,
    old,
    parity,
)
from sharing_one_old_parity_across_the_actual_star_changes import scan


def prod3(a):
    x, y, z = (a >> i & 1 for i in range(3))
    return y * z + 2 * z * x + 4 * x * y


def polar(a, b):
    return prod3(a ^ b) ^ prod3(a) ^ prod3(b)


def f(q, x):
    return parity((q & 7) & x) ^ parity((q >> 3) & prod3(x))


def B(q, x):
    return sum((f(q, x) ^ f(q, 1 << i) ^ f(q, x ^ (1 << i))) << i for i in range(3))


def pairs():
    K = range(8)
    forms = range(64)
    assert all(parity(x & prod3(x)) == (x == 7) for x in K)
    v = {q: tuple(x for x in K if B(q, x) == 0) for q in forms}
    spectra = {
        q: {u for u in K if all(f(q, x) == parity(x & u) for x in v[q])} for q in forms
    }
    weights = {
        q: Counter(
            {a: sum(1 - 2 * (f(q, x) ^ parity(x & a)) for x in K) ** 2 for a in K}
        )
        for q in forms
    }
    failed = 0
    for r, s in product(forms, repeat=2):
        a, b = next(
            (x, y)
            for x in sorted(spectra[r])
            for y in sorted(spectra[s])
            if x ^ y in spectra[r ^ s]
        )
        masks = [(a ^ B(r, x), b ^ B(s, x)) for x in K]
        for q, law in [
            (r, [x for x, y in masks]),
            (s, [y for x, y in masks]),
            (r ^ s, [x ^ y for x, y in masks]),
        ]:
            assert Counter({z: 8 * law.count(z) for z in K}) == weights[q]
        conv = Counter()
        for x, y in product(K, repeat=2):
            conv[x ^ y] += weights[r][x] * weights[s][y]
        failed += any(conv[x] != 64 * weights[r ^ s][x] for x in K)
    print("pairs", len(forms) ** 2, "independent failure", failed)
    assert failed > 0


def bad(u):
    a, b = u & 7, u >> 3
    return (a == 0 and b != 0) or parity(a & b) != (a == 7)


def obstruction():
    full = (1 << 64) - 1
    wrong = sum(bad(u) << u for u in range(64))
    assert all(
        (not bad(u))
        == any((u >> 3) ^ prod3(u & 7) ^ polar(u & 7, x) == 0 for x in range(8))
        for u in range(64)
    )
    tests = [sum((1 - parity(i & x)) << x for x in range(64)) for i in range(64)]
    hist = Counter(
        ((a & b & c & wrong).bit_count(), (a & b & c & full).bit_count())
        for a, b, c in product(tests, repeat=3)
    )
    assert min(hist)[0] > 0
    print(
        "kernels",
        sum(hist.values()),
        "excluded labels",
        wrong.bit_count(),
        "minimum",
        min(hist),
        "multiplicity",
        hist[min(hist)],
    )
    # The seven nonzero radicals sum to the obstruction at 111.
    assert not any(
        all(
            parity(
                x & ((a if x & 1 else 0) ^ (b if x & 2 else 0) ^ (c if x & 4 else 0))
            )
            == (x == 7)
            for x in range(8)
        )
        for a, b, c in product(range(8), repeat=3)
    )


def mixture():
    # Uniform linear three-planes of minimal contact with the forbidden set.
    allowed = {u for u in range(1, 64) if not bad(u)}
    supports = [sum((1 - parity(a & x)) << x for x in range(64)) for a in range(64)]
    good = sum(1 << x for x in allowed)
    planes = {
        a & b & c
        for a, b, c in product(supports, repeat=3)
        if (a & b & c).bit_count() == 8
    }
    chosen = [t for t in planes if (t & good).bit_count() == 6]
    assert len(planes) == 1395 and len(chosen) == 70
    freq = [sum(mask >> x & 1 for mask in chosen) for x in range(64)]
    assert all(
        freq[x] == (70 if x == 0 else 15 if x in allowed else 2) for x in range(64)
    )
    hyper = Counter((p & good).bit_count() for p in supports[1:])
    assert hyper == {12: 35, 16: 28}
    print("mixture", len(planes), len(chosen), Counter(freq), hyper)
    # Compare every projected distribution under the actual uniform-base
    # cubic law at 64 possible changes, without symbolic assumptions.
    counts = [
        sum((u >> 3) ^ prod3(x) ^ prod3(x ^ (u & 7)) == 0 for x in range(8))
        for u in range(64)
    ]
    assert Counter(counts) == {0: 35, 2: 28, 8: 1}
    # Denominators 560 and 64.
    assert sum(abs(64 * n - 560 * w) for n, w in zip(freq, counts)) * 4 == 560 * 64


def signed():
    C, x = old.plant(0)
    data = old.source(C, x, 713)
    with patch.object(late, "PAD", old.PAD):
        printer, true = late.circuit(400, source=lambda: data)
    n, rows = printer.full()
    pair = printer.pair(true)
    del printer
    perm, received = late.rename(n, rows, Random(847))
    del rows
    keep = key.representatives
    states = []

    def copies(*args, **kwargs):
        result = keep(*args, **kwargs)
        states.extend(result)
        return result

    with patch.object(key, "representatives", copies):
        _, clauses, Q, _, _, loops, _, _, _, diff = get_tables(n, received)
    cells = scan(received, loops, diff)
    allbits = (1 << 32) - 1

    def edge(i, j):
        return cells[min(i, j), max(i, j)]

    def consistent(u, k):
        for i, j in cells:
            if i == j:
                continue
            x = u[i] ^ (allbits if k >> loops.index(i) & 1 else 0)
            y = u[j] ^ (allbits if k >> loops.index(j) & 1 else 0)
            if ((x & y) ^ u[edge(i, j)]) not in (0, allbits):
                return False
        return True

    k = next(k for k in range(256) if all(consistent(u, k) for u in states))

    # Validate before reading actual answers or the planted compiler pair.
    def check(t):
        triple = [(edge(t[(i + 1) % 3], t[(i + 2) % 3]), t[i + 3]) for i in range(3)]
        hits = []
        for j in range(32):
            x = states[0]
            actual = sum(
                (((diff[u] ^ diff[v]) >> j) & 1) << i for i, (u, v) in enumerate(triple)
            )
            u = sum((diff[h] >> j & 1) << i for i, h in enumerate(t))
            init = sum(
                ((x[h] >> j & 1) ^ (k >> loops.index(h) & 1)) << i
                for i, h in enumerate(t[:3])
            )
            assert actual == (u >> 3) ^ prod3(u & 7) ^ polar(init, u & 7)
            assert actual or not bad(u)
            hits.append((actual, u))
        return hits, triple

    hist = Counter()
    for p in permutations(loops[:6]):
        hits, ids = check(p)
        hist[sum(not z for z, u in hits)] += 1
    best, ords = max(
        (sum(not z for z, u in check(p)[0]), p) for p in permutations(loops[:6])
    )
    hits, ids = check(ords)
    assert best > 0
    test_key = key.key(old.restore(clauses), Q)
    a, b = [late.relabel(i, perm) for i in pair]
    assert late.satisfied(received, a, b)
    assert all((a ^ b) >> (i - 1) & 1 == z >> test_key & 1 for i, z in diff.items())
    print(
        "signed",
        n,
        len(received),
        k,
        "tested",
        sum(hist.values()) * 32,
        hist,
        "price",
        ids,
        "best mass",
        best,
        "actual",
        test_key,
        hits[test_key],
    )


if __name__ == "__main__":
    pairs()
    obstruction()
    mixture()
    signed()
