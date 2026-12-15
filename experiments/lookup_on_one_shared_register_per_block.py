"""Harmonic subset tests on a product of small tables of unique instances."""

from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb, log, log2, sqrt

from harmonic_witness_deletion import forced, rank, single
from naming_a_multiparty_dnf_term_in_public_clause_activations import (
    public_rows,
    verify,
)
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity


def law(n, kmin):
    for k in range(kmin, n + 1):
        for chosen in combinations(range(n), k):
            yield chosen, F(1, k * comb(n, k))


def nodes():
    # Check the full singleton law, including ties, and the omission of k=1.
    cases = 0
    for n in range(2, 9):
        masks = list(law(n, 2))
        for sizes in combinations(range(1, n + 3), 2):
            a, b = sizes
            counts = [0] * (a - 1) + [1] * (b - a - 1) + [2] * (n + 2 - b)
            o, s = n + 1 - a, b - a - 1
            mass = sum(w for c, w in masks if sum(counts[i] for i in c) == 1)
            assert mass == (F(s, o) - F(s, n) if o else 0)
            assert mass <= (1 - F(o, n) if o else 0)
            cases += 1
    # At a completely occupied node with one leaf per child, the full
    # harmonic charge (including k=1) equals 1 despite no extinction.
    assert sum(w for c, w in law(8, 1) if len(c) == 1) == 1
    tests = 0
    for n in range(2, 27):
        for o in range(1, n + 1):
            for i in range(1, o + 1):
                prefix = F(0)
                for k in range(n, i - 1, -1):
                    prefix += F(i * comb(o, i) * comb(n - o, k - i), k * comb(n, k))
                    if k > i:
                        assert prefix <= F((k - 1) * (n - o), n * (k - i))
                        tests += 1
                assert prefix == 1
    print("nodes, late arrivals", cases, tests)


def all_subsets():
    # N=4, B=2. Enumerate every possible retained subset of 16 labels.
    reads = list(law(4, 2))
    child = {}

    def charges(sizes):
        key = tuple(sorted(sizes))
        if key not in child:
            costs = [(sum(key[i] for i in c), w) for c, w in reads]
            child[key] = tuple(
                sum(w * f(n) for n, w in costs) for f in (single, forced)
            )
        return child[key]

    best = [(F(0), 0)] * 2
    for leafset in range(1 << 16):
        sizes, fees = [], []
        for a in range(4):
            bits = [leafset >> (4 * a + b) & 1 for b in range(4)]
            sizes.append(sum(bits))
            fees.append(charges(bits))
        left = charges(sizes)
        for i in range(2):
            weight = left[i] + sum(row[i] for row in fees) / 4
            best[i] = max(best[i], (weight, leafset))
    assert best[0][0] <= 1
    print(
        "two-block maxima",
        best,
        "normalized",
        [w / (2 * sum(z for _, z in reads)) for w, _ in best],
    )


def negative(bit, w1):
    return w1 if bit else -w1


# One pair of two-bit registers for the two blocks. Each selected
# two-bit circuit fixes the register to a word or is inconsistent.
WORDS = (0, 1, 2, 0, 1, 1, 3, 0)


def circuit(off):
    rows = []
    for i, y in enumerate(WORDS):
        a = i // 4
        x = 1 + 2 * a
        p = 5 + 2 * a
        mismatch = (-negative(i & 1, x), -negative(i >> 1 & 1, x + 1))
        for j in range(2):
            v = negative(y >> j & 1, p + j)
            rows.append((*mismatch, v))
            if not j:
                rows.append((*mismatch, -v if off >> i & 1 else v))
    return rows


def assignments(rows):
    return {
        z
        for z in range(256)
        if all(any(((z >> (abs(x) - 1)) & 1) == (x > 0) for x in row) for row in rows)
    }


def hybrid():
    actual = {off: assignments(circuit(off)) for off in range(256)}
    assert len(actual[0]) == 16
    # Exhibits a nonlinear graph with actual proper ternary clauses.
    assert rank(2 * x + 1 for x in actual[0]) > 5
    mass = [F(0)] * 9
    changes = 0
    rows = 0
    for block in (0, 1):
        for prefix in range(4**block):
            for chosen, w in law(4, 2):
                left = (prefix,) if block else chosen
                right = chosen if block else range(4)
                excluded = [
                    i for i in range(8) if i % 4 not in (left if i < 4 else right)
                ]
                known = {j: v for j, v in enumerate(WORDS) if j not in excluded}
                region = {
                    x + (y << 2) + (known[x] << 4) + (known[4 + y] << 6)
                    for x, y in product(left, right)
                }
                previous = None
                for h in range(9):
                    off = sum(1 << j for j in excluded[:h])
                    words = actual[off]
                    assert region <= words and (h < len(excluded) or region == words)
                    # Slot-sensitive observer that changes when two slots go negative.
                    # For each challenge all regional words come from known fields.
                    outputs = words if off.bit_count() < 2 else {min(words)}
                    value = single(len(region & outputs))
                    mass[h] += w * value / (4**block)
                    changes += previous is not None and previous != value
                    previous = value
                    rows += 1
    assert mass[0] == mass[1] and mass[-1] > mass[0]
    print(
        "ternary offset lists",
        len(actual),
        "steps, changes",
        rows,
        changes,
        "scores",
        *mass,
    )
    # One final graph only. Use both full public marker lists, checking
    # all of its words and a nearby original word from outside the region.
    off = 0b10101101
    inside, outside = actual[off], actual[0] - actual[off]
    assert len(inside) == 2 and outside
    body = HashBody(8, circuit(off))
    m = next(m for m in range(1, 256) if len({parity(x & m) for x in inside}) > 1)
    counts, checks = [], 0
    for mask, z in product((0, 2 * m), range(2)):
        h = body.history(0, 0, [0] * (body.q - 1), mask, z)
        arms = public_rows(body, None, h)
        yield_count = [0, 0]
        for x, b in product(sorted(inside) + [min(outside)], range(2)):
            accept = verify(body, h, b, arms[b], body.complete(h, b, [x]))
            assert accept == (x in inside and b == z ^ parity((mask >> 1) & x))
            yield_count[b] += accept
            checks += 1
        counts.append(yield_count)
    print(
        "signed", body.n, len(body.base), checks, sorted(inside), min(outside), counts
    )


def schedules():
    # Rigorously lower H_(2^r)-1 by r ln 2 - 1, showing a
    # positive gap without enumerating a large table.
    for k in (16, 24, 48, 80, 120):
        v = 2**k
        for r, b in (
            (1, (16 * v + k * k - 1) // (k * k)),
            (k, (16 * v + k * k - 1) // (k * k)),
            (ceil(v / sqrt(k)), 1),
        ):
            arity = b * (v + r)
            prob = 1 / sqrt(arity) if b > 1 else log2(arity) / arity
            den = b * (0.5 if r == 1 else r * log(2) - 1)
            assert (prob * den > 1) == (r > 1)
            # Multiplexed witness bits versus allocating a register per source.
            if r < 128:
                assert b * v * 2**r > b * v
            print(
                "sizes",
                k,
                "blocks",
                b,
                "selector length",
                r,
                "ratio",
                round(prob * den, 5),
                "log2 test budget/v at evaluator degree 3",
                round((b * r + 5 * r) / v, 6),
            )


if __name__ == "__main__":
    nodes()
    all_subsets()
    hybrid()
    schedules()
