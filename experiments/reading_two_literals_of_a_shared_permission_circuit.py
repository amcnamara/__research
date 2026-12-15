"""Measure the free readout on the same 1,024 affine SAT restrictions.

The optimization here is only over conjunctions of subsets of the ten raw
positive mask bits, with arbitrary signs in the final readout. The unrestricted
comparison in the proof uses a different family.
"""

from collections import Counter
from itertools import combinations, product

import z3
from sharing_boolean_elimination_under_the_affine_permission_guard import (
    check_layout,
    compile_packet_solver,
    leaf,
    pattern,
)

N = 10
U = (1 << (1 << N)) - 1
X = pattern(leaf(x) for x in range(1 << N))
Y = U ^ X
PAIR = (3, 10, 17, 18, 68, 100, 136, 152, 260, 320, 352, 522, 640, 657)
INPUT = (
    3,
    7,
    24,
    27,
    66,
    82,
    86,
    129,
    192,
    216,
    472,
    578,
    586,
    641,
    657,
    704,
    708,
    842,
    913,
)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def truth(mask):
    return pattern(i & mask == mask for i in range(1 << N))


ATOMS = tuple(bits((1 << N) - 1))
M = tuple(m for m in range(1 << N) if leaf(m) and not any(leaf(m ^ b) for b in bits(m)))
assert len(M) == 14 and X.bit_count() == 362
assert all(leaf(i) == any(i & m == m for m in M) for i in range(1 << N))


def lower(active, target):
    # A product needs only variables in one minimal positive. For free pairs
    # any full minimal positive can instead use the two children at its root.
    # For input-as-one-side we allow the full product, including that root.
    useful = [
        i for i in range(1, 1 << N) if any(i & m == i and (i != m or active) for m in M)
    ]
    names = {i: z3.Bool(f"g{i}") for i in useful if i.bit_count() > 1}
    s = z3.SolverFor("QF_FD")

    def terms(m):
        return z3.Or(
            [
                z3.And(names.get(a, True), names.get(b, True))
                for a, b in combinations(useful, 2)
                if a | b == m and b != m
            ]
        )

    for m, g in names.items():
        s.add(z3.Implies(g, terms(m)))
    for m in M:
        if active:
            s.add(z3.Or(names[m], *(names[m ^ i] for i in bits(m))))
        else:
            s.add(terms(m))
    s.add(z3.AtMost(*names.values(), target))
    status = s.check()
    print(
        "input side" if active else "any pair",
        len(names),
        "flags, budget",
        target,
        status,
    )
    assert status == z3.unsat


def partitions(k):
    if k == 0:
        yield ()
        return
    b = 1 << (k - 1)
    for p in partitions(k - 1):
        yield p + (b,)
        for j, v in enumerate(p):
            yield p[:j] + (v | b,) + p[j + 1 :]


def any_gate():
    # Each binary gate joins at most two earlier components.
    counts = Counter()
    for p in partitions(N):
        if all(sum(bool(c & m) for c in p) <= 2 for m in M):
            counts[len(p)] += 1
    assert counts == {1: 1, 2: 511, 3: 2}
    print("arbitrary gates, surviving component counts", dict(counts))


def readout(bank):
    # Count all signs. Intersections are missing on Y and attained on X.
    features = {i: truth(i) for i in ATOMS}
    for w in bank:
        a, b = next((a, b) for a, b in combinations(features, 2) if a | b == w)
        features[w] = features[a] & features[b]
        assert features[w] == truth(w)
    signals = [s for g in features.values() for s in (g, U ^ g)]
    totals = []
    for partners in (signals, signals[: 2 * N], [U]):
        found = 0
        for p, q in product(signals, partners):
            if not (p & q & Y):
                found |= p & q
        assert found & ~X == 0
        totals.append(found.bit_count())
    print("feature count, hits using any pair / raw partner / alone", len(bank), totals)
    return totals


class LiteralDAG:
    """Explicit gates with no simplification. Count both rails when both are used."""

    def __init__(self):
        self.val = [0, U]
        self.ops = []
        for i in ATOMS:
            self.val.extend((truth(i), U ^ truth(i)))
        self.start = len(self.val)

    def grow(self, join, a, b):
        self.ops.append((join, a, b))
        self.val.append(
            self.val[a] | self.val[b] if join else self.val[a] & self.val[b]
        )
        return len(self.val) - 1

    def all(self, *args):
        g = args[0]
        for h in args[1:]:
            g = self.grow(False, g, h)
        return g

    def any(self, *args):
        g = args[0]
        for h in args[1:]:
            g = self.grow(True, g, h)
        return g

    def replay(self, flipped, base):
        # base is an already evaluated and separately charged copy of H.
        v = self.val[: self.start]
        for join, a, b in self.ops:
            g = v[a] | v[b] if join else v[a] & v[b]
            v.append(U ^ g if len(v) in flipped else g)
        return v[-1] & base


def guard(base):
    assert base == X
    c = LiteralDAG()
    feat = {m: (2 * i + 2, 2 * i + 3) for i, m in enumerate(ATOMS)}
    for w in PAIR:
        a, b = next((a, b) for a, b in combinations(feat, 2) if a | b == w)
        p, q = feat[a], feat[b]
        feat[w] = (c.all(p[0], q[0]), c.any(p[1], q[1]))
        assert c.val[feat[w][0]] == truth(w) == U ^ c.val[feat[w][1]]
    selected = list(PAIR) + list(PAIR[:2])
    # On this projection all five-bit addresses have both labels. E contains
    # one true row per address. Synthesize its flag directly for this finite test.
    reps = [next(x for x in range(j, 1024, 32) if leaf(x)) for j in range(32)]

    def pattern_gate(value, k, invert=False):
        f = c.any if invert else c.all
        return f(*(2 * i + 2 + (int(not (value >> i) & 1) ^ invert) for i in range(k)))

    yes = c.any(*(pattern_gate(x, N) for x in reps))
    no = c.all(*(pattern_gate(x, N, True) for x in reps))
    assert (
        c.val[yes] == U ^ c.val[no]
        and c.val[yes].bit_count() == 32
        and not c.val[yes] & Y
    )
    ell = 2 * 4 + 2
    finals = []
    for i, m in enumerate(selected):
        t, nt = feat[m]
        hard = [int(reps[i + 16 * r] & m == m) for r in (0, 1)]
        b, nb = (
            c.any(
                c.all(yes, c.any(c.all(ell ^ 1, hard[0] ^ r), c.all(ell, hard[1] ^ r))),
                c.all(no, sig),
            )
            for r, sig in enumerate((t, nt))
        )
        assert c.val[b] == U ^ c.val[nb]
        addr = pattern_gate(i, 4)
        for r in (0, 1):
            a = c.all(addr, ell ^ (1 - r))
            terminal = c.all(c.any(t, c.all(a, nb)), c.any(nt, c.all(a, b)))
            assert c.val[terminal] == c.val[a] and c.val[terminal] & Y
            finals.append((terminal, (t, nt), reps[i + 16 * r]))
    c.any(*(f for f, _, _ in finals))
    assert len({c.val[f] & Y for f, _, _ in finals}) == 32
    assert c.replay(set(), base) == base and c.val[-1] == U
    for f, p, x in finals:
        assert (c.replay({f}, base) >> x) & 1 == 0
        assert (c.replay(set(p), base) >> x) & 1 == 0
    print(
        "guard gates including final AND, distinct sensitive ends",
        len(c.ops) + 1,
        len(finals),
    )


def run():
    any_gate()
    a = readout(PAIR)
    b = readout(INPUT)
    d = readout(PAIR + M)
    assert a[0] == b[0] == b[1] == d[2] == 362 and a[1] < 362 and not a[2] and not b[2]
    names, layout, _, inputs, _ = check_layout()
    net, _, [(h, _)] = compile_packet_solver(names, layout, [0])
    print("base cost", net.stats(h))
    table = net.evaluate(inputs, (1 << 1040) - 1)
    guard(table[h] & U)
    print("Z3", z3.get_version_string())
    lower(True, len(INPUT) - 1)
    lower(False, len(PAIR) - 1)


if __name__ == "__main__":
    run()
