"""One legal sign edit per address, charging an inspected raw prefix.

Reduced exercise of the neighbour swap, using the genuine gates and all
physical signed clauses. The verifier knows the layout. The all-sign
parity chooser does not need it. No search guarantee on arbitrary inputs.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random
from unittest.mock import patch

import checking_eight_equal_gains_on_the_signed_public_diagonal as late
from reading_a_free_suffix_after_the_hidden_odd_powers import (
    B, constraints, product_gate, ternary,
)
from testing_unequal_private_dimensions_on_two_signed_words import CORE, ok
from one_reversed_literal_for_each_genuine_pair import group


SOURCE = CORE[:3] + CORE[4:]
ANSWER, = [x for x in range(64) if ok(SOURCE, x)]
FIRST = 9 + B
WIDTH = 2048
BANK = [range(0, 4), range(4, 8), range(8, 10)]
SELECT = tuple(product(*BANK))
LEAVES = [(j, d) for j in range(3) for d in range(32)]
TAPS = (1, 2, 3, 7, 8)


def label(t):
    # On a two-element bank, the off pattern has index XOR one.
    return t[0] + 4 * (t[1] - 4) + 16 * (9 - t[2])


def sign_change(centre, leaf):
    changed = [i for i, (c, e) in enumerate(zip(centre, leaf, strict=True)) if c != e]
    i, = changed
    assert sum(c == -e for c, e in zip(centre[i], leaf[i], strict=True)) == 1
    assert all(c == e or c == -e for c, e in zip(centre[i], leaf[i], strict=True))
    return i


def source(P, where=None):
    """Only the first block's first coefficient row receives P."""
    rows = list(group(9))
    for clause in SOURCE:
        rows.append(tuple((FIRST + abs(t) - 1) * (1 if t > 0 else -1) for t in clause))
    last = FIRST + 5
    assignment = ANSWER << (FIRST - 1)
    shift = late.parity(P & (1 + 2 * ANSWER))
    u = shift ^ (where[1] if where else 0)
    assignment |= late.X[u & 7] | ((u >> 3) << 6)

    def allocate(b):
        nonlocal last, assignment
        last += 1
        assignment |= int(b) << (last - 1)
        return last

    def get(t):
        return assignment >> (abs(t) - 1) & 1 ^ (t < 0)

    def short(*terms):
        rows.extend(ternary(terms, WIDTH))

    def xor(i, j):
        t = allocate(get(i) ^ get(j))
        rows.extend((a * i, b * j, -a * b * t) for a, b in product((1, -1), repeat=2))
        return t

    def total(terms):
        t, *rest = terms
        for i in rest:
            t = xor(t, i)
        return t

    blocks, switches = [], []
    for j in range(3):
        active = where is not None and where[0] == j
        h = allocate(active)
        switches.append(h)
        d = where[1] if active else 0
        selected = {d & 3, 4 + ((d >> 2) & 3), 9 - (d >> 4)}
        c = [allocate(i in selected if active else i >= 4) for i in range(10)]
        blocks.append(c)
        for i in range(10):
            short(h, -c[i] if i < 4 else c[i])
        for bank in BANK:
            for a, b in combinations(bank, 2):
                short(-h, -c[a], -c[b])
            short(-h, total([c[t] for t in bank]))
        for t in SELECT:
            i, a, b = t
            rows.append((c[i] if where == (j, label(t)) else -c[i], -c[a], -c[b]))

    # All old positions are visited, including those with coefficient zero.
    end = last
    flags = [allocate(0) for _ in TAPS]
    rng = Random(1729)
    prefix = None
    raw_ranges = []
    for i, (tap, flag) in enumerate(zip(TAPS, flags, strict=True)):
        short(-flag, 9)
        base = [rng.getrandbits(7) for _ in range(4)]
        base.append(base[0] ^ base[1] ^ base[2] ^ base[3])
        answers = []
        for j, coeff in enumerate(base):
            if i == j == 0:
                coeff ^= P
            subset = {FIRST + a for a in range(6) if (coeff >> (1 + a)) & 1}
            c = coeff & 1
            if j < 3:
                b = BANK[i // 2]
                marks = [a for a in b if ((a - b[0]) >> (i % 2)) & 1]
                subset.update(blocks[j][a] for a in marks)
                # The length-two bank's one bit is 1 at the off setting.
                c ^= int(i == 4)
            start = t = allocate(c)
            short(t if c else -t)
            for a in range(FIRST, end + 1):
                if a in subset:
                    t = xor(t, a)
                else:
                    v = allocate(get(t))
                    short(t, -v)
                    short(-t, v)
                    t = v
            raw_ranges.append((j, start, t))
            answers.append(t)
        v = flag
        for j, t in enumerate(answers):
            v = xor(v, t)
            if i == j == 0:
                prefix = v
        assert get(v) == get(tap)
        short(-v, tap)
        short(v, -tap)
    products = {}
    for a, b in combinations(range(1, 7), 2):
        v = allocate(get(a) & get(b))
        rows.extend(product_gate(v, a, b, WIDTH))
        products[a, b] = v
    for row in constraints(6, late.X):
        short(-total([b if not a else products[a, b] for a, b in row]))
    assert last <= WIDTH
    for v in range(last + 1, WIDTH + 1):
        short(-v)
    assert all(any(map(get, clause)) for clause in rows)
    return rows, assignment, u, (switches, prefix, raw_ranges)


def build():
    with patch.object(late, "PAD", WIDTH):
        for seed in range(400, 500):
            v = late.circuit(seed, source=lambda: source(0))
            if v is not None:
                return v[0]
    raise ValueError


def edited():
    centre, _, _, meta = source(0)
    marks = set()
    cases = {}
    for leaf in LEAVES:
        rows, x, u, data = source(0, leaf)
        assert data == meta and u == leaf[1]
        marks.add(sign_change(centre, rows))
        cases[0, leaf] = x
    assert len(marks) == len(LEAVES)
    for P in range(128):
        original, a, y, data = source(P)
        updated, b, z, data2 = source(P, (0, 1))
        assert data == data2 == meta and (y ^ z) == 1
        assert sign_change(original, updated) in marks
        assert len(centre) == len(original)
        cases[P, None] = a
        cases[P, (0, 1)] = b
    return cases, meta


def full():
    f = build()
    n, rows = f.full()
    common = len(source(0)[0])
    order = list(range(1, n + 1))
    rng = Random(847)
    rng.shuffle(order)
    perm = [0] + [j if rng.getrandbits(1) else -j for j in order]

    def named(c):
        return tuple(perm[t] if t > 0 else -perm[-t] for t in c)

    cases, (switches, prefix, ranges) = edited()
    assert all(prefix < a or prefix > b for _, a, b in ranges)
    assert ANSWER == 43 and len(cases) == 351
    # Bit slices in pairs of lanes, on exactly the same physical indexing.
    first = {case: 2 * j for j, case in enumerate(cases)}
    width = 2 * len(cases)
    all_bits = (1 << width) - 1
    odd = (all_bits // 3) << 1
    signed = [0] * (2 * n + 1)
    columns = [0] * (n + 1)
    for i in range(1, WIDTH + 1):
        columns[i] = sum(3 << first[q] for q, x in cases.items() if (x >> (i - 1)) & 1)

    def read(t):
        return columns[abs(t)] ^ (all_bits if t < 0 else 0)

    for i, (op, args) in f.ops.items():
        if op == "fix":
            val = all_bits * args[0]
        elif op == "copy":
            val = read(args[0])
        else:
            a, b = (read(v) for v in args)
            val = a ^ b if op == "xor" else a & b
            assert op in ("xor", "and")
        columns[i] = val
    for ij, v in f.tags.items():
        columns[v] = read(f.base[ij]) ^ (odd & read(f.delta[ij]))
    for i in range(1, n + 1):
        signed[perm[i]] = columns[i]
        signed[-perm[i]] = all_bits ^ columns[i]
    for j in range(common, len(rows)):
        a, b, c = named(rows[j])
        assert signed[a] | signed[b] | signed[c] == all_bits
    # Include all sign-dependent clauses and each P-dependent coefficient.
    positions = set()
    for q, at in first.items():
        old, x, _, _ = source(*q)
        assert len(old) == common and x == cases[q]
        if q[1] is not None:
            original = source(q[0])[0]
            i = sign_change(original, old)
            left, right = named(original[i]), named(old[i])
            assert sum(c < 0 for c in left) % 2 != sum(c < 0 for c in right) % 2
            positions.add(i)
        for row in old:
            a, b, c = named(row)
            assert ((signed[a] | signed[b] | signed[c]) >> at) & 3 == 3
    assert len(positions) == len(LEAVES)
    tag_names = list(f.tags.values())
    dif = {}
    for q, at in first.items():
        dif[q] = sum(1 << j for j, v in enumerate(tag_names)
                     if (signed[perm[v]] >> at) & 3 in (1, 2))
        assert dif[q]
    print("physical names", n, "clauses", len(rows), "genuine pairs", len(cases))
    centre = dif[0, None]
    # Weight-parity law on all masks with weight parity equal to the
    # number of negative signs modulo two. All edits switch between
    # disjoint supports. Different cuts on two pairs are independent
    # fair bits under either law if the change vectors differ.
    neq = sum(dif[0, t] != centre for t in LEAVES)
    print("distinct lifted changes", len(set(dif[0, t] for t in LEAVES)))
    assert neq == 93
    print("unsigned", Fraction(neq, 2 * len(LEAVES)), "signed", 0)
    # Pick a loop that changes at both addresses for an inspected bit
    # multiplied by it. Using the block's switch here violates the reserve.
    twin = dif[0, (0, 1)]
    loops = [f.tags[i, i] for i in range(8)]
    loop = next(perm[t] for t in loops if twin & centre & (1 << tag_names.index(t)))

    def test(q, control):
        at = first[q]
        assert ((signed[loop] >> at) & 3) in (1, 2)
        lit = signed[perm[control]]
        assert (lit >> at) & 3 in (0, 3)
        return (lit >> at) & 1

    base = test((0, None), prefix)
    signed_gain = {}
    for guess in range(64):
        gain = 0
        for P in range(128):
            centre, leaf = (P, None), (P, (0, 1))
            a = test(centre, prefix) ^ base
            b = test(leaf, prefix) ^ base
            assert a ^ b == 1 and a == late.parity(P & (1 + 2 * ANSWER))
            assert test(centre, switches[0]) == 0 and test(leaf, switches[0]) == 1
            guessed = late.parity(P & (1 + 2 * guess))
            # Real advantage when the guessed orientation is correct.
            gain += (a == guessed) - (b == guessed)
        signed_gain[guess] = Fraction(gain, 128)
    assert signed_gain[ANSWER] == 1 and sum(v != 0 for v in signed_gain.values()) == 1
    assert test((0, (1, 1)), switches[0]) == test((0, None), switches[0])
    assert test((0, (1, 1)), prefix) == test((0, None), prefix)
    print("corrected prefix", prefix, "orientation counts", Counter(signed_gain.values()))
    print("ineligible control", switches[0], "spurious signed gain", 1)


if __name__ == "__main__":
    full()
