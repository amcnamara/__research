"""Choose one of a fixed menu of old erasures after the root map.

The feedback index is shared by every old assignment on one exterior.
The old side receives just that index and sends only the retained bits.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from unittest.mock import patch

from adding_three_crossing_sums_to_the_signed_root_question import (
    flip,
    groups,
    incidence,
    key,
    late,
    old,
    parity,
    read,
)
from checking_the_alternating_masks_on_partial_old_stores import rank


def all_maps():
    # Separate the cost of weighting from independent tuple counting.
    n, b = 5, 3
    points = range(1 << n)
    cases = [tuple(range(16)), (0, 1, 2, 4, 8, 16, 31)]
    for v in cases:
        masses = Counter()
        expectation = F()
        for rows in product(points, repeat=b):
            labels = [
                sum(((x & r).bit_count() % 2) << i for i, r in enumerate(rows))
                for x in v
            ]
            # Squares of unnormalized Fourier sums on the projected cell.
            weights = [
                sum(1 - 2 * parity(u & t) for u in labels) ** 2 for t in range(1 << b)
            ]
            assert sum(weights) == 8 * sum(c * c for c in Counter(labels).values())
            v0 = len(v) ** 2
            mass = sum(weights[1:])
            assert weights[0] == v0
            pairs = mass**2 - sum(w**2 for w in weights[1:])
            if mass >= 4 * v0:
                assert 4 * pairs >= mass**2
            expectation += pairs
            masses[F(mass, v0)] += 1
        scale = len(points) ** b * len(v) ** 4
        assert F(expectation, scale) == F(42, len(v) ** 2)
        print(
            "cell",
            len(v),
            "mom",
            F(expectation, scale),
            "tail",
            sum(m for t, m in masses.items() if t >= 3),
            flush=True,
        )
    count = Counter(rank(m) for m in product(range(16), repeat=3))
    success = sum(c for r, c in count.items() if r <= 1)
    assert success == 106
    print("three by four", count, "at least two missing", F(success, 4096))


def weights(labels, inside):
    # One exact dyadic trial, correcting on no other label.
    x = [0] * 8
    R = 2 if len(inside) > 2 else 1
    W = 0
    for a in range(256):
        col = [1 - 2 * parity(a & z) for z in labels]
        w = (R - sum(col[i] for i in inside)) ** 2
        W += w
        for i, s in enumerate(col):
            x[i] += w * s
    assert W == 256 * (R**2 + len(inside))
    slots = 1 << (W - 1).bit_length()
    assert all(x[i] == (-2 * R * 256 if i in inside else 0) for i in range(8))
    return tuple(F(1, 2) - F(z, 2 * slots) for z in x)


def check_public(n, rows):
    names, B, clauses, diff = read(n, rows)
    loops = incidence(n, rows)
    values = [
        sum(((diff[t] >> j) & 1) << i for i, t in enumerate(loops)) for j in range(32)
    ]
    _, index, labels = groups(values, B)
    base = old.restore(clauses)
    packed = key.right_inverse(names, B)
    assert len(names) == 37
    stores = []
    for j in range(32):
        x = sum((packed[t] >> j & 1) << i for i, t in enumerate(names))
        assert key.key(x, B) == j
        assert old.restore(flip(clauses, x ^ base)) == x
        stores.append(x)
    image = [index[key.key(1 << i, B)] for i in range(37)]
    print("images", image)
    erased = 5
    # Consecutive windows and a power-of-two family of scattered windows.
    windows = [sum(1 << ((i + t) % 37) for t in range(erased)) for i in range(37)]
    rng = Random(204)
    controls = [sum(1 << j for j in rng.sample(range(37), erased)) for _ in range(256)]
    family = windows + controls
    costs = [rank(image[i] for i in key.bits(mask)) for mask in family]
    assert Counter(costs[:37]) == {3: 32, 2: 5}
    assert Counter(costs[37:]) == {3: 209, 2: 45, 1: 2}
    print("windows", Counter(costs[:37]), "scattered", Counter(costs[37:]))
    computed = {}

    def check(mask):
        possible = {0}
        for t in key.bits(mask):
            possible |= {x ^ image[t] for x in possible}
        report = Counter()
        for actual, x in enumerate(stores):
            sent = x & ~mask
            center = index[key.key(sent, B)]
            inside = tuple(sorted(i ^ center for i in possible))
            if inside not in computed:
                computed[inside] = weights(labels, set(inside))
            probs = computed[inside]
            assert index[actual] in inside
            real = probs[index[actual]]
            proposed = sum(probs[i] for i in index) / 32
            report[real, proposed] += 1
        assert len(report) == 1 and sum(report.values()) == 32
        return next(iter(report))

    gain = {}
    for i in range(len(family)):
        result = check(family[i])
        assert result == gain.setdefault(costs[i], result)
    assert gain == {
        3: (F(5, 8), F(5, 8)),
        2: (F(3, 4), F(5, 8)),
        1: (F(3, 4), F(9, 16)),
    }
    print("real and proposed", gain)
    for s in [0, 1, 2, 4, 8]:
        chosen = min(range(1 << s), key=lambda i: costs[37 + i])
        assert chosen == {0: 0, 1: 1, 2: 1, 4: 1, 8: 120}[s]
        print(
            "bits",
            s,
            "query",
            chosen,
            "rank",
            costs[37 + chosen],
            "means",
            check(controls[chosen]),
        )
    for nsel in [1, 2, 4]:
        best = Counter(min(c) for c in combinations(costs[:37], nsel))
        print("best", nsel, best)
    return names, base, diff, key.key(base, B)


def signed():
    C, x = old.plant(0)
    data = old.source(C, x, 713)
    with patch.object(late, "PAD", old.PAD):
        circuit, w = late.circuit(400, source=lambda: data)
    n, rows = circuit.full()
    words = circuit.pair(w)
    del circuit
    perm, R = late.rename(n, rows, Random(847))
    del rows
    print("signed", n, len(R), flush=True)
    names, x, diff, k = check_public(n, R)
    a, b = [late.relabel(i, perm) for i in words]
    assert late.satisfied(R, a, b)
    assert sum(((a >> (i - 1)) & 1) << j for j, i in enumerate(names)) == x
    assert a ^ b == sum(1 << (i - 1) for i, d in diff.items() if d >> k & 1)


if __name__ == "__main__":
    import sys

    all_maps()
    if "--signed" in sys.argv:
        signed()
