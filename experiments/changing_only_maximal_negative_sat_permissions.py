"""A sharpness control on actual SAT permissions.

Only table cells with a changed truth label are positive in the local test.
Every cell, including a changed one, is a genuine NO. This is intentional.
The finite loss audit is uniform over all circuits at the reported budget.
"""

from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from math import comb
from random import Random

import z3
from check_binary_rank_selectors_on_both_affine_sat_restrictions import (
    decode_corner,
    permission_index,
)


def graph(h, seed):
    """Three perfect matchings before dropping one hole."""
    rng = Random(seed)
    es = set()
    for _ in range(3):
        p = list(range(h))
        rng.shuffle(p)
        es.update((i, j) for i, j in enumerate(p) if j < h - 1)
    return sorted(es)


def check_boundary(h, es, t0):
    def check(side):
        c = Counter(j for i, j in es if i in side)
        return sum(d == 1 for d in c.values())

    return [min(check(a) for a in combinations(range(h), t)) for t in range(1, t0 + 1)]


def fphp(h, es):
    edges = list(enumerate(es, 1))
    for i in range(h):
        yield tuple(k for k, (u, v) in edges if u == i)
    for (j, a), (k, b) in combinations(edges, 2):
        if a[0] == b[0] or a[1] == b[1]:
            yield (-j, -k)


def core(h, es):
    rows = list(fphp(h, es))
    assert all(1 <= len(a) <= 3 for a in rows)
    b = [None] + [z3.Bool(f"v_{i}") for i in range(len(es))]
    solver = z3.Solver()
    use = [z3.Bool(f"take_{i}") for i in range(len(rows))]
    for c, r in zip(use, rows, strict=True):
        solver.add(z3.Implies(c, z3.Or([b[abs(x)] == (x > 0) for x in r])))
    active = list(range(len(rows)))

    def check(S):
        status = solver.check(*[use[i] for i in S])
        assert status in (z3.sat, z3.unsat)
        return status == z3.sat

    assert not check(active)
    # Try deleting binary rows first, in a fixed order.
    for j in sorted(range(len(rows)), key=lambda j: (len(rows[j]) != 2, j)):
        S = [a for a in active if a != j]
        if not check(S):
            active = S
    assert not check(active)
    assert all(check([a for a in active if a != j]) for j in active)
    return [rows[j] for j in active]


def layout(rows, last, t):
    """An independent fresh-name switch at each of t two-literal clauses."""
    groups = []
    bit = 0
    for r in rows:
        d = 3 - len(r)
        assert d in (0, 1, 2)
        choices = 2 if d == 1 and bit < t else 1
        for b in range(choices):
            pads = tuple(range(last + 1, last + d + 1))
            last += d
            packets = [
                (*r, *(p * s for p, s in zip(pads, ss, strict=True)))
                for ss in product((1, -1), repeat=d)
            ]
            groups.append((bit if choices > 1 else None, b, packets))
        bit += choices > 1
    assert bit == t
    return last + 3, groups


def literal_audit(h, seed, t):
    es = graph(h, seed)
    boundary = check_boundary(h, es, 5)
    assert all(5 * x >= 2 * (j + 1) for j, x in enumerate(boundary))
    rows = core(h, es)
    n, groups = layout(rows, len(es), t)
    size = 8 * comb(n, 3)
    wires = {}
    for k, b, cls in groups:
        for r in cls:
            j = permission_index(n, r)
            assert j not in wires and decode_corner(n, j) == tuple(sorted(r, key=abs))
            wires[j] = (k, b)

    def required(z):
        return [j for j, (k, b) in wires.items() if k is None or ((z >> k) & 1) == b]

    def emit(z):
        out = bytearray([1]) * size
        for j in required(z):
            out[j] = 0
        return out

    assert len(required(0)) + 2 * t == len(wires)
    pin = [
        permission_index(n, ((n - 2) * q, (n - 1) * s, n * r))
        for q, s, r in product((1, -1), repeat=3)
    ]
    assert all(j not in wires for j in pin)
    split = [decode_corner(n, j) for j in (pin[0], pin[-1])]
    assert split[1] == tuple(-z for z in split[0])
    assert all(
        any(
            any((a > 0) == s for a, s in zip(clause, word, strict=True))
            for clause in split
        )
        for word in product((False, True), repeat=3)
    )
    partial = Counter((j // 8, (j % 8).bit_count() % 2) for j in wires)
    assert max(partial.values()) <= 2
    positions = sorted(wires)
    rng = Random(seed)
    tests = [
        0,
        (1 << t) - 1,
        *(1 << k for k in range(t)),
        *(rng.randrange(1 << t) for _ in range(6)),
    ]
    digests = []
    released = 0
    for z in tests:
        blob = emit(z)
        assert blob.count(0) == len(required(z))
        assert all(
            blob[j] == (k is not None and ((z >> k) & 1) != b)
            for j, (k, b) in wires.items()
        )
        digests.append(sha256(blob).hexdigest()[:16])
        if z in (0, (1 << t) - 1):
            print("original signed vector", n, len(blob), digests[-1])
        if z in (0, (1 << t) - 1, tests[-1]):
            # Decode from the complete serialized array. Every one-clause
            # release is checked independently of the original deletion proof.
            R = [decode_corner(n, j) for j, a in enumerate(blob) if not a]
            v = [None] + [z3.Bool(f"q_{i}") for i in range(n)]
            sat = z3.Solver()
            links = [z3.Bool(f"req_{i}") for i in range(len(R))]
            for c, r in zip(links, R, strict=True):
                sat.add(z3.Implies(c, z3.Or([v[abs(i)] == (i > 0) for i in r])))
            assert sat.check(*links) == z3.unsat
            for i in range(len(links)):
                reduced = links[:i] + links[i + 1 :]
                assert sat.check(*reduced) == z3.sat
                # A released clause gives a genuine positive. One of two
                # opposite signed strengthenings always preserves the answer.
                assert any(
                    sat.check(*reduced, z3.Or([v[abs(j)] == (j > 0) for j in p]))
                    == z3.sat
                    for p in split
                )
                released += 1

    fixed = [j for j, (k, b) in wires.items() if k is None]
    pick = [
        [[j for j, (k, b) in wires.items() if k == i and b == v] for v in (0, 1)]
        for i in range(t)
    ]

    def detects(R):
        return all(j in R for j in fixed) and all(
            any(set(bundle) <= R for bundle in pair) for pair in pick
        )

    seen = set()
    for z in range(1 << t):
        R = set(required(z))
        assert detects(R) and len(R) == len(required(0))
        # Pack the local switches to avoid storing one full array per cell.
        key = sum(int(j in R) << i for i, j in enumerate(positions))
        assert key not in seen
        seen.add(key)
    print(
        "source, edges, boundaries, core, padded",
        h,
        len(es),
        boundary,
        dict(Counter(map(len, rows))),
        len(required(0)),
    )
    print(
        "switches, host positions, different arrays, all releases",
        t,
        len(wires),
        len(seen),
        released,
    )
    return n


def private_audit(seed=37, bits=8, count=64, budget=4):
    rng = Random(seed)
    m = 1 << bits
    labels = [rng.randrange(2) for z in range(m * m)]
    positives = [z for z, v in enumerate(labels) if v]
    print("changed", seed, len(positives), sha256(bytes(labels)).hexdigest()[:16])
    # For every changed word, draw negative cells by changing one half.
    # No other cell is declared positive on this projection.
    seen = set()
    missing = []
    for shift in (0, bits):
        negatives = [
            [a for a in range(m) if not labels[(a << shift) | (b << (bits - shift))]]
            for b in range(m)
        ]
        sample = []
        for z in positives:
            b = (z >> (bits - shift)) & (m - 1)
            choices = rng.sample(negatives[b], count)
            seen.update((a << shift) | (b << (bits - shift)) for a in choices)
            sample.append(sum(1 << a for a in choices))
        # For each subset S of varying bits compute which positives
        # have no sampled negative on this axis with that exact restriction.
        masks = {}
        for k in range(budget + 2):
            for subset in combinations(range(bits), k):
                mask = sum(1 << j for j in subset)
                classes = [0] * m
                for a in range(m):
                    classes[a & mask] |= 1 << a
                no = bytearray((len(positives) + 7) // 8)
                for j, z in enumerate(positives):
                    if not sample[j] & classes[(z >> shift) & mask]:
                        no[j // 8] |= 1 << (j % 8)
                masks[mask] = int.from_bytes(no, "little")
                if k <= 1:
                    assert not masks[mask]
        missing.append(masks)
    assert all(not labels[y] for y in seen)

    def peak(width):
        cells = [
            ((missing[0][a] | missing[1][b]).bit_count(), a, b)
            for a in missing[0]
            for b in missing[1]
            if a.bit_count() + b.bit_count() == width
        ]
        assert len(cells) == comb(2 * bits, width)
        return len(cells), max(cells)

    cols, (worst, A, B) = peak(budget + 1)
    print(
        "common negatives, private negatives, axis incidences",
        len(seen),
        2 * count,
        len(positives) * 2 * count,
    )
    print("columns, largest miss, bits fixed in each half", cols, worst, bin(A), bin(B))
    # Every gate in any size-budget decision depends on at most budget+1
    # distinct input literals in its cone. A fresh name on either axis
    # projects to a literal. Every other permission projects to a constant.
    assert budget * worst < len(positives)
    return labels, positives


if __name__ == "__main__":
    literal_audit(14, 883, 16)
    for seed in (37, 38):
        private_audit(seed)
