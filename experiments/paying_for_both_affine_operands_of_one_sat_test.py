"""Test actual clause masks for the fixed-kernel lower bound and its limit.

All bits denote deletions. The check matrix in the small circuits has
columns (1, binary label), hence every three distinct columns independent.
"""

from functools import reduce
from itertools import combinations, product
from math import comb
from random import Random

from check_binary_rank_selectors_on_both_affine_sat_restrictions import decode_corner
from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions, public


def bits(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def subsets(basis):
    words = [0]
    for b in basis:
        words += [x ^ b for x in words]
    return words


def missed(v, a):
    """A bit is set for each clause falsified by a."""
    return sum(
        1 << public(v, tuple(-i if a >> (i - 1) & 1 else i for i in triple))
        for triple in combinations(range(1, v + 1), 3)
    )


def small_planes():
    v = 8
    n = 8 * comb(v, 3)
    corners = [missed(v, a) for a in range(1 << v)]

    def yes(x):
        return any(not (c & x) for c in corners)

    # All eight signs on one triple. Every genuine solution permits flips
    # in a hyperplane of this kernel, so a singleton YES is impossible.
    for c in corners:
        assert (c & 255).bit_count() == 1
    # All independent direction pairs within this triple. Arrange three
    # true corners and a single negative by choosing the other deletions.
    count = 0
    for u, vv in combinations(range(1, 256), 2):
        a, b = next(
            (i, j)
            for i, j in combinations(range(8), 2)
            if ((u >> i & vv >> j) ^ (u >> j & vv >> i)) & 1
        )
        left = next(c for c in corners if c >> a & 1)
        right = next(c for c in corners if c >> b & 1)
        group = subsets([u, vv])
        bad = next(x for x in group if x >> a & x >> b & 1)
        origin = (((1 << n) - 1) ^ (left | right)) ^ (bad & ~(left | right))
        assert all(yes(origin ^ x) == (x != bad) for x in group)
        count += 1

    rng = Random(1859)
    trials = 0
    for width in [9, 17, 25]:
        for _ in range(24):
            # Dense independent shifts with pivots on consecutive signs.
            W = [1 << j | (rng.getrandbits(n - width) << width) for j in range(width)]
            c = max(corners, key=lambda c: (c & ((1 << width) - 1)).bit_count())
            U = [W[i] for i in bits(c & ((1 << width) - 1))][: (width + 7) // 8]
            assert len(U) == (width + 7) // 8
            walks = subsets(U)
            for _attempt in range(20):
                x = rng.getrandbits(n) & ~c
                if all(not yes(x ^ u) for u in walks[1:]):
                    break
            else:
                raise AssertionError("failed to find a clean translate")
            assert yes(x)
            # Every tuple of one fewer affine tests has a non-origin
            # match, even considering all linear parts. Constants cancel.
            for probes in combinations(range(1, len(walks)), len(U) - 1):
                assert any(
                    all((u & form).bit_count() % 2 == 0 for form in probes)
                    for u in range(1, len(walks))
                )
            trials += 1
    print("planes", count, "dense sections", trials)


def test_boundary():
    """Viability of each local orientation is constant on an answer."""
    n = 8 * comb(6, 3)
    cases = 0
    rng = Random(1859)
    for d, t in [(1, 1), (1, 2), (2, 1), (2, 2)]:
        f = d * t
        scopes = range(f)
        free = sum(255 << (8 * j) for j in scopes)
        alpha = [missed(6, i) for i in range(64)]
        for trial in range(8):
            out = rng.getrandbits(n) & rng.getrandbits(n) & ~free
            out &= ~alpha[trial]
            viable = {a & free for a in alpha if not a & out}
            for candidate in viable:
                groups = []
                for j in range(t):
                    group = sum(
                        1 << i for i in list(bits(candidate))[j * d : (j + 1) * d]
                    )
                    assert group.bit_count() == d
                    groups.append(group)
                assert sum(groups) == candidate
                # Even when every permission not certified by these t
                # gates on this fiber is deleted, an actual witness remains.
                adverse = out | (free ^ candidate)
                assert any(not adverse & a for a in alpha)
            for word in range(256 if f == 1 else 512):
                row = out | (word if f == 1 else rng.getrandbits(n) & free)
                actual = any(not a & row for a in alpha)
                assert actual == any(not c & row for c in viable)
                cases += 1
    print("tables on threshold fibers", cases)


def pieces(d):
    # First improve the expected one-quarter by choosing the best linear
    # functional on the distinct binary names of the variables.
    width = (d - 1).bit_length()
    labels = [
        sum((((i - 1) & z).bit_count() % 2) << (i - 1) for i in range(1, d + 1))
        for z in range(1 << width)
    ]
    todo = []
    for t in combinations(range(1, d + 1), 3):
        mask = sum(1 << (i - 1) for i in t)
        for a in subsets([1 << (i - 1) for i in t[1:]]):
            todo.append((mask, a))
    while todo:

        def fits(y, z):
            mask, a = y
            return ((z ^ a) & mask) in (0, mask)

        z = max(labels, key=lambda z: sum(fits(y, z) for y in todo))
        used = [y for y in todo if fits(y, z)]
        assert 4 * len(used) >= len(todo)
        todo = [y for y in todo if not fits(y, z)]
        yield (
            z,
            [
                tuple(
                    -i if z >> (i - 1) & 1 else i
                    for i in range(1, d + 1)
                    if mask >> (i - 1) & 1
                )
                for mask, _ in used
            ],
        )


class Diagram:
    """Signed references. Duplicating both rails costs two ordinary gates."""

    def __init__(self, n):
        self.n = n
        self.gates = []
        self.products = 0

    def gate(self, op, a, b):
        self.gates.append((op, a, b))
        return self.n + len(self.gates)

    def mul(self, a, b):
        self.products += 1
        return self.gate("&", a, b)

    def xor(self, a, b):
        return self.gate("|", self.gate("&", a, -b), self.gate("&", -a, b))

    def eval(self, rows):
        vals = [0] * (self.n + 1)
        for i, row in enumerate(rows):
            for j in row:
                vals[j + 1] |= 1 << i
        full = (1 << len(rows)) - 1

        def read(k):
            return vals[k] if k > 0 else full ^ vals[-k]

        for op, a, b in self.gates:
            x, y = read(a), read(b)
            vals.append(x & y if op == "&" else x | y)
        return vals


def instance(v):
    n = 8 * comb(v, 3)
    d = v - 6
    h, p = d + 1, d + 2
    info = []
    circuit = Diagram(n)
    side = [[], []]
    data = set()
    for g, (a, triples) in enumerate(pieces(d)):
        flag = set()
        for i in range(1, d + 1):
            # i = h xor a_i.
            y = -i if a >> (i - 1) & 1 else i
            for sign, extra in product([-1, 1], repeat=2):
                flag.add(public(v, (sign * y, -sign * h, extra * p)))
        assert len(flag) == 4 * d
        pairs = [(public(v, t), public(v, tuple(-i for i in t))) for t in triples]
        prods = [circuit.mul(x + 1, y + 1) for x, y in pairs]
        for x, y in pairs:
            assert x not in data and y not in data
            data.update([x, y])
        checks = [reduce(circuit.xor, prods)]
        for j in range((len(pairs) - 1).bit_length()):
            checks.append(
                reduce(circuit.xor, (x for i, x in enumerate(prods) if i >> j & 1))
            )
        clear = reduce(circuit.mul, [-test for test in checks])
        active = reduce(circuit.mul, [j + 1 for j in sorted(flag)])
        side[g % 2].append(-circuit.mul(active, -clear))
        info.append((a, flag, pairs))
    assert len(data) == 8 * comb(d, 3)
    assert all(len(f - e) >= 4 for (_, f, _), (_, e, _) in combinations(info, 2))
    arms = [reduce(circuit.mul, b) for b in side]

    r = list(range(d + 1, v + 1))
    special = []
    for t, z in [(r[:3], (r[0], r[1], r[3])), (r[3:], (r[2], r[3], r[4]))]:
        lock = {
            public(v, tuple(sign * u for sign, u in zip(s, t)))
            for s in product([-1, 1], repeat=3)
        }
        special.append((lock, public(v, z)))
    blocks = [S | {b} for S, b in special]
    assert blocks[0].isdisjoint(blocks[1])
    blocks.append(set(range(n)) - blocks[0] - blocks[1])
    parity = reduce(
        circuit.xor, [reduce(circuit.xor, [i + 1 for i in sorted(B)]) for B in blocks]
    )
    # Evaluate the actual two-AND mux. A shared XOR circuit instead uses
    # one product for the same scalar at the final choice.
    out = circuit.gate("|", circuit.mul(-parity, arms[0]), circuit.mul(parity, arms[1]))
    assert out == n + len(circuit.gates)
    return circuit, info, special


def exercise(v):
    C, info, special = instance(v)
    d = v - 6
    solver = Permissions(v)

    def mask(g, row):
        if len(row) % 2 != g % 2:
            row = row | {special[0][1]}
        return row

    def ok(row, word):
        return all(
            any((word >> (abs(x) - 1) & 1) == (x > 0) for x in decode_corner(v, j))
            for j in row
        )

    checks = 0
    test = []
    for g, (a, flag, pairs) in enumerate(info):
        for i, (x, y) in enumerate(pairs):
            row = mask(g, flag | {x, y})
            # The extra parity adjustment can be satisfied on reserve
            # variable d+4 at both ends.
            assert ok(row - {x}, a | 1 << (d + 3))
            assert ok(row - {y}, (a ^ ((1 << d) - 1)) | 1 << d | 1 << (d + 3))
            if i == 0:
                solver.check(row, False)
                solver.check(row - {x}, True)
                solver.check(row - {y}, True)
            checks += 1
            test.extend([row, row - {x}, row - {y}])
        if g == 0:
            base = test[0]
            assert C.eval([base ^ {j} for j in range(C.n)])[-1] == (1 << C.n) - 1
        if len(test) >= 1200 or g == len(info) - 1:
            want = sum(1 << j for j in range(len(test)) if j % 3)
            assert C.eval(test)[-1] == want
            test = []

    # Two nearby rejected-by-SAT placements preserve every value of this
    # whole implementation on at least one of the placements.
    anchors = []
    for j in range(8):
        true = {i for i in range(C.n) if i % 8 == j}
        assert ok(true, 0 if j != 7 else (1 << v) - 1)
        copy = [true]
        for lock, b in special:
            other = true | lock
            if len(other) % 2 != len(true) % 2:
                other = other ^ {b}
            assert lock <= other
            copy.append(other)
        anchors.extend(copy)
    table = C.eval(anchors)
    assert table[-1] == (1 << len(anchors)) - 1
    assert all(not ((x ^ (x >> 1)) & (x ^ (x >> 2)) & 0x249249) for x in table)

    # Flat of rank three in a single kernel. Three repetitions in the
    # left pivots suffice. Mix the other directions on the actual inputs.
    rng = Random(v)
    g, (a, flag, pairs) = max(enumerate(info), key=lambda p: len(p[1][2]))
    assert len(pairs) >= 9
    rest = [j for _, _, group in info for pair in group for j in pair]
    bases = []
    for i in range(3):
        delta = {j for j in rest if rng.randrange(4) == 0}
        delta.difference_update(x for x, _ in pairs)
        delta.update(x for x, _ in pairs[3 * i : 3 * i + 3])
        bases.append(delta)
    paths = []
    for s in range(8):
        row = set()
        for k in bits(s):
            row ^= bases[k]
        paths.append(row)
    survives = [0] * 8

    def used(row):
        return reduce(
            int.__xor__,
            ((2 * i + 1) for i, (x, y) in enumerate(pairs) if x in row and y in row),
            0,
        )

    witness = None
    for s in range(512):
        y0 = {pairs[k][1] for k in bits(s)}
        good = [not used(p ^ y0) for p in paths]
        for k, b in enumerate(good):
            survives[k] += b
        if sum(good) == 1:
            witness = y0
    assert witness is not None and max(survives[1:]) <= 64
    sub = [mask(g, flag | (witness ^ p)) for p in paths]
    assert C.eval(sub)[-1] == 1
    for i, row in enumerate(sub):
        solver.check(row, i == 0)
    print(
        "v, n, arms, paid, signed, rejected, maximum collisions",
        v,
        C.n,
        len(info),
        C.products - 1,
        2 * len(C.gates),
        checks,
        max(survives[1:]),
    )


if __name__ == "__main__":
    small_planes()
    test_boundary()
    for v in [12, 14, 18, 22]:
        exercise(v)
