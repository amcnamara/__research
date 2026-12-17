"""Test a rank comparison on the change from a real to a substitute score.

A lifted inconsistent four-equation core leaves a unique old word in
mode zero. Verify the true trial and the indicated competing clauses
after arbitrary signing. The finite calculation does not establish
any growth rate.
"""

import gc
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
from unittest.mock import patch

import numpy as np
from checking_the_old_clauses_under_every_proposed_power_address import (
    ALL,
    PAIRS,
    SYN,
    fold,
    symbolic,
)
from lifting_a_hidden_flat_in_the_address_sign_test import support
from pricing_a_genuine_address_by_public_quadratic_derivatives import (
    early,
    late,
    source,
)
from testing_a_signed_determinant_at_the_true_address import cut

OFFSET = 8 + early.B
# Every index appears an even number of times. The targets sum to one.
G = ((0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 4))
A, B = 32, 1024
FULL = (1 << (A * B)) - 1
MOD = 101
PAD = 4800


def table(f):
    return int.from_bytes(
        np.packbits(np.broadcast_to(f, (A, B)), bitorder="little").tobytes(), "little"
    )


def array(mask):
    return (
        np.unpackbits(
            np.frombuffer(mask.to_bytes(A * B // 8, "little"), dtype=np.uint8),
            bitorder="little",
        )
        .astype(np.int64)
        .reshape(A, B)
    )


class Trial:
    def __init__(self):
        self.clauses = []
        self.cross = []
        # Full truth tables on the 32 x 1024 alternatives.
        left, right = np.arange(A)[:, None], np.arange(B)[None, :]
        self.w = [0, FULL]
        self.w += [table(left >> j & 1) for j in range(5)]
        self.w += [table(right >> j & 1) for j in range(10)]
        self.flag = {}
        for t, p in enumerate(G):
            for a in product(range(2), repeat=3):
                x, y, z = [(2 + i) * (1 if bit else -1) for i, bit in zip(p, a)]
                first = self.gate("and", self.gate("and", x, y), z)
                x, y, z = [7 + 2 * i + bit for i, bit in zip(p, a)]
                parity = self.gate("xor", self.gate("xor", x, y), z)
                violation = -parity if t == 0 else parity
                self.cross.append((-1, -first, -violation))
        self.clauses.extend(self.cross)
        self.start = len(self.w)
        self.n = self.start + 25 + 2
        n = self.n
        self.clauses = [tuple(n if i == "pad" else i for i in c) for c in self.clauses]
        self.clauses.extend(
            tuple((n - 2 + i) * v for i, v in enumerate(vv))
            for vv in product((-1, 1), repeat=3)
            if min(vv) < 0
        )
        self.clauses.extend(
            (1, -j, n) for j in [*range(2, 17), *range(self.start, self.start + 25)]
        )
        # The finite control uses individual sides for each private
        # chain. The last filler of each sets its exit.
        rng = Random(1882094)
        self.cols = [rng.getrandbits(25) for _ in range(n + 1)]
        for j in range(2, self.start):
            x = array(self.w[j])
            if np.all(x == x[:, :1]):
                self.cols[j] &= (1 << 12) - 1
            else:
                assert np.all(x == x[:1, :])
                self.cols[j] >>= 12
                self.cols[j] <<= 12
        self.cols[self.start : self.start + 25] = [1 << i for i in range(25)]
        self.masks = [
            [
                sum((v >> (5 * i + j) & 1) << p for p, v in enumerate(self.cols))
                for j in range(5)
            ]
            for i in range(5)
        ]
        # True old word is off, with input indices, data and fillers zero.
        self.actual = self.base() ^ 1
        assert all(any(early.bit(self.actual, j) for j in row) for row in self.clauses)

    def gate(self, op, x, y):
        key = op, x, y
        if key in self.flag:
            return self.flag[key]
        u, v = (self.w[abs(t)] ^ (FULL if t < 0 else 0) for t in (x, y))
        i = len(self.w)
        self.flag[key] = i
        if op == "and":
            self.w.append(u & v)
            self.clauses.extend([(-x, -y, i), (-i, x, "pad"), (-i, y, "pad")])
        else:
            self.w.append(u ^ v)
            self.clauses.extend(
                (s * x, t * y, -s * t * i) for s, t in product((-1, 1), repeat=2)
            )
        return i

    def base(self):
        return sum((u & 1) << (j - 1) for j, u in enumerate(self.w[1:], 1))

    def exits(self, word):
        v = self.cols[0]
        for i in support(word):
            v ^= self.cols[1 + i]
        return v

    def source(self):
        data = source(self.n, self.actual, [], [], self.masks, PAD)
        data[0].extend(
            tuple((OFFSET + abs(j)) * (1 if j > 0 else -1) for j in row)
            for row in self.clauses
        )
        return data

    def responses(self, orig):
        # V carries baseline readings. In a substituted pair, BOTH
        # readings are additionally flipped by the same mask in M.
        V = [0] + [3 * (orig >> i & 1) for i in range(PAD)]
        M = [0] * (1 + PAD)
        base = self.base()
        for j, m in enumerate(self.w[1:], 1):
            M[OFFSET + j] = m ^ (FULL * (m & 1))
        for i in range(25):
            u = 0
            for j in range(1, self.start):
                if self.cols[j] >> i & 1:
                    u ^= M[OFFSET + j]
            M[OFFSET + self.start + i] = u
        t = OFFSET + self.n + 5
        for i in range(25):
            t += 1
            for j in range(1, self.n + 1):
                t += 1
                M[t] = M[t - 1] ^ (M[OFFSET + j] if self.cols[j] >> i & 1 else 0)
            assert M[t] == 0
            if i == 4:
                self.prefix = t + 2
            if i % 5 == 4:
                t += 5
        raw = self.exits(self.actual)
        for a in range(32):
            target = raw ^ sum(1 << (5 * j) for j in support(a ^ fold(raw)))
            u = base | ((target ^ self.exits(base)) << (self.start - 1))
            _, w, query, _ = source(self.n, u, [], [], self.masks, PAD)
            assert query == a and self.exits(u) == target
            for j in support(w):
                V[1 + j] |= PAIRS[a]
        return V, M


def bad_clauses(perm, rows, V, M):
    n = len(perm) - 1
    weight = [0] * (2 * n + 1)
    flips = [0] * (2 * n + 1)
    for i, p in enumerate(perm[1:], 1):
        weight[p] = V[i]
        weight[-p] = V[i] ^ ALL
        flips[p] = flips[-p] = M[i]
    bad = []
    for r in rows:
        i, j, k = r
        assert abs(i) != abs(j) and abs(j) != abs(k) and abs(i) != abs(k)
        a, b, c = weight[i], weight[j], weight[k]
        assert (a | b | c) & 3 == 3
        x, y, z = flips[i], flips[j], flips[k]
        if (
            (not x and a & SYN == SYN)
            or (not y and b & SYN == SYN)
            or (not z and c & SYN == SYN)
        ):
            continue
        if not (x or y or z):
            assert a | b | c == ALL
            continue
        for fa, fb, fc in product(range(2), repeat=3):
            hits = (a ^ (ALL * fa)) | (b ^ (ALL * fb)) | (c ^ (ALL * fc))
            if hits & SYN == SYN:
                continue
            miss = (
                (x if fa else FULL ^ x)
                & (y if fb else FULL ^ y)
                & (z if fc else FULL ^ z)
            )
            if not miss:
                continue
            assert not (hits & SYN)
            bad.append(miss)
    return bad


def rank(mat):
    m = mat.copy() % MOD
    used = 0
    for j in range(m.shape[1]):
        loc = np.flatnonzero(m[used:, j])
        if len(loc) == 0:
            continue
        i = used + loc[0]
        m[[used, i]] = m[[i, used]]
        v = m[used] * pow(int(m[used, j]), -1, MOD) % MOD
        m[used + 1 :] = (m[used + 1 :] - m[used + 1 :, j : j + 1] * v) % MOD
        used += 1
        if used == m.shape[0]:
            break
    return used


def pattern():
    a, b = np.arange(A)[:, None], np.arange(B)[None, :]
    values = [1 - 2 * (b >> (2 * j + ((a >> j) & 1)) & 1) for j in range(5)]
    density = np.ones((A, B), dtype=np.int64)
    expected = []
    for t, p in enumerate(G):
        u = (-1 if t == 0 else 1) * np.prod([values[j] for j in p], axis=0)
        density += u
        for v in product(range(2), repeat=3):
            match = np.prod([((a >> j) & 1) == c for j, c in zip(p, v)], axis=0)
            expected.append(table((u == -1) * match))
    psi = np.prod(values, axis=0)
    witness = psi * density
    assert np.array_equal(witness @ psi.T, B * np.eye(A, dtype=np.int64))
    return expected, witness, psi


def multipliers(V, M, perm):
    # On both printed words, multiply the factors (2 + actual bit)
    # modulo 101 at every slot at the first proposed address.
    # Common positive scalar factors are included.
    ex = Counter()
    for i, p in enumerate(perm[1:], 1):
        t = V[i] >> 2 & 3
        count = (t ^ (3 if p < 0 else 0)).bit_count()
        ex[M[i], count] += 1
    y = np.ones((A, B), dtype=np.int64)
    for (mask, count), v in ex.items():
        f = array(mask)
        assert np.all(f == f[:1, :]) or np.all(f == f[:, :1])
        lo = pow(2, (2 - count) * v, MOD) * pow(3, count * v, MOD) % MOD
        hi = pow(2, count * v, MOD) * pow(3, (2 - count) * v, MOD) % MOD
        y = (y * np.where(f, hi, lo)) % MOD
    assert not np.any(y == 0) and rank(y) == 1
    return y


def check_score(trial, V, perm, loops, images, root):
    back = {abs(p): (i, p < 0) for i, p in enumerate(perm[1:], 1)}
    key = perm[trial.prefix]

    def packet(slot):
        out = 0
        for j, v in enumerate((*loops, key)):
            i, b = back[abs(v)]
            out |= ((V[i] >> slot & 1) ^ b ^ (v < 0)) << j
        return out

    def win(slot):
        return cut(packet(slot), packet(slot + 1), range(1, 9), images, 9, 1)

    actual = win(0)
    fake = [win(2 + 2 * j) for j in range(32)]
    assert fake[root] == actual
    assert set(fake) == {Fraction(17, 32), Fraction(15, 32)}
    base = sum(fake) / 32
    assert base == Fraction(1, 2)
    assert sum(x - base for x in fake) == 0
    print("prefix", key, actual, base, flush=True)
    # If the selected literal has the other orientation, flip the
    # correction to favor the actual pair. The mean remains 1/2.
    return 32 * abs(actual - base)


def main():
    example = Trial()
    data = example.source()
    print("old", example.n, len(example.clauses), data[2], flush=True)
    with patch.object(late, "PAD", PAD):
        f, true = late.circuit(400, source=lambda: data)
    size, cl = f.full()
    perm, rows = late.rename(size, cl, Random(847))
    del cl
    actual = tuple(late.relabel(w, perm) for w in f.pair(true))
    assert actual[0] != actual[1] and late.satisfied(rows, *actual)
    print("signed", size, len(rows), flush=True)
    model = late.read(size, rows, power=4)
    assert not model.unsafe
    cells, images = late.quotient(model, 256)
    assert tuple(c.bit_length() for c in cells) == model.loops
    assert len(images) == 8 and all(m.bit_count() == 4 for m in images)
    V, M = example.responses(true)
    symbolic(f, V, M)
    bad = bad_clauses(perm, rows, V, M)
    del f, rows
    expected, witness, psi = pattern()
    assert Counter(bad) == Counter(expected)
    heavy = multipliers(V, M, perm)
    drops = Counter(rank(witness * array(m) * heavy) for m in bad)
    assert max(drops) <= 4
    print("rank", rank(witness), rank(heavy), sorted(drops.items()), flush=True)
    assert drops == Counter({3: 32})
    assert all(not M[t] for t in [example.prefix])
    assert all(not M[t] for t, p in enumerate(perm[1:], 1) if abs(p) in model.loops)
    delta = check_score(example, V, perm, model.loops, images, data[2])
    assert delta == 1
    # Scale the signed comparison by 32. The address average of
    # (score - matched - delta) is -1. Subtract a square of a linear
    # function of two table entries. Its mean is determined by the
    # pair marginals. Check all projected entries before reduction mod 101.
    raw = np.arange(B)[None, :]
    sq = (1 + (raw & 1) + (raw >> 2 & 1)) ** 2
    small = -(witness * (1 + sq)) @ psi.T
    assert (np.diag(small) == -11 * B // 2).all()
    assert all(
        not small[x, y] for x in range(A) for y in range(A) if (x ^ y).bit_count() > 2
    )
    assert np.count_nonzero(small) == A
    # Using both alternatives of the same input creates genuine off-diagonal terms.
    sq = (1 + (raw & 1) + (raw >> 1 & 1)) ** 2
    small = -(witness * (1 + sq)) @ psi.T
    assert (np.diag(small) == -11 * B // 2).all()
    assert all(
        small[x, y] == (-B // 2 if x ^ y == 1 else 0)
        for x in range(A)
        for y in range(A)
        if x != y
    )
    assert np.count_nonzero(small) == 2 * A
    print(
        "projection",
        set(map(int, np.diag(small))),
        np.count_nonzero(small),
        rank(small),
        flush=True,
    )


if __name__ == "__main__":
    gc.disable()
    try:
        main()
    finally:
        gc.enable()
