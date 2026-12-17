"""Amplify a difference in question timing on the same signed prints.

Use a six-bit seed (two elements of F8), append its three product bits,
and change nine old signs in a 37-name instance. Vary the corresponding
nine coefficients and the constant in one early chain. The 65536 trials
share the later gates and layout. Check the early and late clauses by
parallel evaluation and check the signed interface for every trial.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
from unittest.mock import patch

import a_full_old_cube_before_the_genuine_quadratic_score as old

late = old.late
N = old.N
Y = range(64)
ROWTYPES = range(1024)
ALL = (1 << 64) - 1
REPEAT = ((1 << 65536) - 1)//ALL
FULL = ALL*REPEAT
FIRST_OLD = 9 + old.early.B
FIRST_GATE = FIRST_OLD + N + 5


def mul(u, v):
    r = 0
    for i in range(3):
        if v >> i & 1:
            r ^= u
        u <<= 1
        if u & 8:
            u ^= 11
    return r


def code(y):
    return y | mul(y & 7, y >> 3) << 6


def parity(v):
    return v.bit_count() & 1


def matrix():
    for a in range(1, 64):
        tally = Counter(code(y) ^ code(y ^ a) for y in Y)
        assert len(tally) == 8 and set(tally.values()) == {8}
    chars = [sum(parity(code(y) & a) << y for y in Y) for a in range(512)]
    assert len(set(chars)) == 512
    assert {abs(64-2*x.bit_count()) for x in chars[1:]} == {0, 8}
    # For a four-bit message, five independent recoverable rows would
    # give at most 16 bins. Parseval upper bound below 1/16 rules it out.
    assert Fraction(1, 32) + Fraction(31, 32*64) < Fraction(1, 16)
    # A family of 8 initial choices covers at most 120 nonzero rows.
    # Match this bound by 8 disjoint 4-spaces in a fixed hyperplane.
    def field16(a, b):
        c = 0
        for j in range(4):
            if b >> j & 1:
                c ^= a
            a <<= 1
            if a & 16:
                a ^= 19
        return c
    covered = set()
    for t in range(8):
        rows = [i | field16(t, i) << 4 for i in range(16)]
        assert len({chars[x] for x in rows}) == 16
        assert not covered.intersection(rows[1:])
        covered.update(rows[1:])
        assert all(rows[x] ^ rows[y] == rows[x ^ y] for x, y in product(range(16), repeat=2))
    assert len(covered) == 120
    print("nonzero directions", len(covered), len(chars)-1, flush=True)


def variant(base, key, x):
    # Change a single private row, keeping every other random choice.
    class Toggled(Random):
        first = True

        def getrandbits(self, k):
            v = super().getrandbits(k)
            if self.first:
                self.first = False
                return v ^ key
            return v
    with patch.object(old, "Random", Toggled):
        return old.source(base, x, 713)


def early(base, x, encode=code, changes=ROWTYPES, width=9):
    """Index 64*q+y toggles the coefficients in changes[q].
    Each affected gate group selects between two disjoint templates.
    """
    assert len(changes) == 1024 and max(changes) < (2 << width)
    assert 1 <= width <= N
    codes = [encode(y) for y in Y]
    assert max(codes) < 1 << width
    fixed = old.source(base, x, 713)
    prefix = fixed[0]
    data = []
    for y in Y:
        c = codes[y]
        v = [tuple(-z if c >> (abs(z)-1) & 1 else z for z in clause)
             for clause in base]
        assert old.restore(v) == x ^ c
        data.append([variant(v, j, x ^ c)[1] for j in range(2)])
    words = [[sum(old.early.bit(p[j], i+1) << y for y, p in enumerate(data))*REPEAT
              for i in range(old.PAD)] for j in range(2)]
    changed = {}
    for i in range(width+1):
        flag = sum(ALL << (64*q) for q in ROWTYPES if changes[q] >> i & 1)
        other = variant(base, 1 << i, x)[0]
        here = {j for j, c in enumerate(other) if prefix[j] != c}
        assert len(here) == 4 and not here.intersection(changed)
        changed.update({j: (flag, other[j]) for j in here})

    pins = [sum((codes[y] >> i & 1) << y for y in Y)*REPEAT for i in range(width)]
    flips = [sum(sum(parity((changes[q] & ((2 << j)-1)) & (1 | (x ^ codes[y]) << 1))
                     << y for y in Y) << (q*64) for q in ROWTYPES) for j in range(width+1)]
    # A prefix uses exactly the changed coefficients already scanned.
    word = [0]
    for i, (w, v) in enumerate(zip(*words, strict=True), 1):
        step = i-FIRST_GATE
        select = flips[step] if 0 <= step <= width else flips[-1]
        word.append(w ^ ((w ^ v) & select))

    def satisfied(row, planted=False):
        value = 0
        for t in row:
            u = word[abs(t)]
            if planted and 0 <= abs(t)-FIRST_OLD < len(pins):
                u ^= pins[abs(t)-FIRST_OLD]
            value |= u ^ (FULL if t < 0 else 0)
        return value

    lo = len(list(old.early.group(9)))
    for j, row in enumerate(prefix):
        actual = satisfied(row, lo <= j < lo+len(base))
        if j in changed:
            flag, alt = changed[j]
            actual ^= flag & (actual ^ satisfied(alt))
        assert actual == FULL
    addresses = [sum((word[t] >> i & 1) << j
                     for j, t in enumerate(old.early.TAPS)) for i in range(65536)]
    for j in range(1, 9):
        test = sum(((old.early.X[z & 7] | (z >> 3) << 6) >> (j-1) & 1) << i
                   for i, z in enumerate(addresses))
        assert word[j] == test
    return fixed, addresses

def late_part(fixed):
    """Bits indexed by 2*z+endpoint. Names 9..PAD only enter copies.
    Check these with their alias relations instead of fixing their value.
    """
    with patch.object(late, "PAD", old.PAD):
        f, word = late.circuit(400, source=lambda: fixed)
    n, rows = f.full()
    prefix = fixed[0]
    assert rows[:len(prefix)] == prefix
    perm, signed = late.rename(n, rows, Random(847))
    print("layout", n, len(signed), flush=True)
    assert late.satisfied(signed, *(late.relabel(t, perm) for t in f.pair(word)))
    values = [0]*(n+1)
    for i in range(1, 9):
        values[i] = sum(3 << (2*z) for z in range(32)
                        if (old.early.X[z & 7] | ((z >> 3) << 6)) >> (i-1) & 1)
    free = {i: i for i in range(9, old.PAD+1)}

    def read(t):
        return values[abs(t)] ^ (ALL if t < 0 else 0)

    for t, (op, args) in f.ops.items():
        if op == "fix":
            values[t] = ALL if args[0] else 0
        elif op == "copy":
            if abs(args[0]) in free:
                assert args[0] > 0
                free[t] = free[args[0]]
            else:
                values[t] = read(args[0])
        else:
            a, b = args
            assert abs(a) not in free and abs(b) not in free
            assert op in ("xor", "and")
            values[t] = read(a) ^ read(b) if op == "xor" else read(a) & read(b)
    assert f.core == n
    for j, t in f.tags.items():
        values[t] = read(f.base[j]) ^ (0xAAAAAAAAAAAAAAAA & read(f.delta[j]))
    assert all(abs(t) not in f.tags.values() for op, args in f.ops.values()
               if op != "fix" for t in args)

    early_rows = Counter(frozenset(perm[t] if t > 0 else -perm[-t] for t in row)
                         for row in prefix)
    kept = {abs(perm[i]) for i in range(1, old.PAD+1)}
    symbols = {abs(perm[t]): free[t] * (1 if perm[t] > 0 else -1) for t in free}
    flag = [0]*(2*n+1)
    for j in range(1, n+1):
        flag[perm[j]] = values[j]
        flag[-perm[j]] = values[j] ^ ALL
    copied = 0
    for a, b, c in signed:
        if abs(a) in kept and abs(b) in kept and abs(c) in kept:
            row = frozenset((a, b, c))
            assert early_rows[row] > 0
            early_rows[row] -= 1
        elif abs(a) in symbols or abs(b) in symbols or abs(c) in symbols:
            used = {symbols[abs(t)]*(1 if t > 0 else -1)
                    for t in (a, b, c) if abs(t) in symbols}
            assert any(-t in used for t in used)
            copied += 1
        else:
            assert flag[a] | flag[b] | flag[c] == ALL
    assert not any(early_rows.values())
    loops = [abs(perm[f.tags[j, j]]) for j in range(8)]
    delta = [sum(((flag[t] >> (2*z) ^ flag[t] >> (2*z+1)) & 1) << i
                 for i, t in enumerate(loops)) for z in range(32)]
    assert all(d.bit_count() == 4 for d in delta)
    assert all(parity(22 & d) == 1-(z & 1) for z, d in enumerate(delta))
    print("late", len(early_rows), copied, "diagonal", [loops[i] for i in (1, 2, 4)])
    return delta


def main():
    matrix()
    base, x = old.plant(0)
    assert old.search(base) == [x]
    fixed, addresses = early(base, x)
    delta = late_part(fixed)
    old_count = Counter()
    receiver = Random(713)
    initial = 0
    for _ in range(5):
        initial ^= receiver.getrandbits(N+1)
    for q in ROWTYPES:
        row = initial ^ q
        for y in Y:
            a, b = y & 7, y >> 3
            # First send a. The receiver then asks for the coefficient
            # acting on b, then gets a single old parity bit in return.
            request = sum(parity((row >> 1) & (code(a | (1 << j+3)) ^ a)) << j
                          for j in range(3))
            answer = parity(request & b)
            guessed = answer ^ parity(row & (1 | (x ^ a) << 1))
            z = addresses[q*64+y]
            assert guessed == z & 1
            # Choose mask 22 for zero and an independent uniform mask
            # for one. At a substituted address both are fair.
            old_count[y] += 1 if guessed else 2*parity(delta[z] & 22)
    assert set(old_count.values()) == {1536}
    print("signed", len(addresses), "actual", Fraction(min(old_count.values()), 2048),
          "matched 1/2")


if __name__ == "__main__":
    main()
