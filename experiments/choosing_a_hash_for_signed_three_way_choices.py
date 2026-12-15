"""Two hash laws on the same signed SAT inputs. No supplied word or bucket.

The binary obstruction concerns individual histories, never a typical row list.
The ternary reader needs every designated triple to have an exact-one table,
and its extra local relations to be affine over the three letter indices.
"""

from collections import defaultdict
from itertools import pairwise, product
from math import comb
from random import Random

from forced_public_choices_in_two_activation_halves import ternary
from naming_a_multiparty_dnf_term_in_public_clause_activations import (
    public_rows,
    slot,
    verify,
)
from one_activation_body_for_all_hashes_and_parity_masks import (
    Alphabet,
    HashBody,
    bits,
    parity,
)
from passive_histories_on_a_public_noise_verifier import read_source

LETTERS = (1, 2, 4, 6, 5, 3, 0, 7)


def encode(x, n, signs):
    x ^= signs
    z = []
    for i in range(0, n - 2, 3):
        j = LETTERS.index((x >> i) & 7)
        z.extend([j % 3, j // 3])
    z.extend((x >> i) & 1 for i in range(n - n % 3, n))
    return z


def groups(n, clauses):
    table = defaultdict(set)
    for row in clauses:
        if (
            len(row) != 3
            or len(set(map(abs, row))) != 3
            or not all(1 <= abs(i) <= n for i in row)
        ):
            raise ValueError("not a proper input")
        js = tuple(sorted(abs(i) - 1 for i in row))
        table[js].add(sum(1 << (abs(x) - 1 - js[0]) for x in row if x < 0))
    signs = 0
    used = []
    for i in range(0, n - 2, 3):
        banned = table[i, i + 1, i + 2]
        choices = [
            s for s in range(8) if all((j ^ s) in banned for j in (0, 3, 5, 6, 7))
        ]
        used.append(bool(choices))
        if choices:
            signs |= choices[0] << i
    return signs, all(used) and n % 3 == 0


def cube(k, signs):
    return [
        tuple(
            (3 * i + j + 1) * (-1 if (w ^ (signs >> (3 * i))) >> j & 1 else 1)
            for j in range(3)
        )
        for i in range(k)
        for w in (0, 3, 5, 6, 7)
    ]


def sum_table(indices, value, s):
    """Forbid every off-plane tuple of one true literal in each block."""
    for abc in product(range(3), repeat=3):
        if sum(abc) % 3 != value:
            yield tuple(
                (3 * i + 1 + t) * (1 if (s >> (3 * i + t)) & 1 else -1)
                for i, t in zip(indices, abc, strict=True)
            )


def width(k):
    return (3**k).bit_length() - 1


def wires(blocks):
    classes = defaultdict(list)
    for i, block in enumerate(blocks):
        assert len(set(block)) == 3
        for j, a in enumerate(block):
            classes[a].append(3 * i + j)
    rows = []
    for c in classes.values():
        rows.extend((1 << a) | (1 << b) for a, b in pairwise(c))
    assert all(r.bit_count() == 2 for r in rows)
    return rows, classes


def binary_rank(rows):
    pivots = {}
    for r in rows:
        while r and r.bit_length() in pivots:
            r ^= pivots[r.bit_length()]
        if r:
            pivots[r.bit_length()] = r
    return len(pivots)


def compile_nor(n, gates, accept=True):
    """The last NOR output is optionally identified with the forced one."""
    blocks = [("E", "a", "b"), ("E", "a", "c"), ("E", "b", "c")]
    assert gates
    for i, (x, y) in enumerate(gates):
        assert 0 <= x < n + i and 0 <= y < n + i
        t = "E" if i == len(gates) - 1 and accept else n + i
        r, s = ("r", i), ("s", i)
        blocks.extend([(x, r, t), (y, s, t), (r, s, ("z", i))])
    assert set(range(n)) <= {a for block in blocks for a in block}
    k = len(blocks)
    m = len(wires(blocks)[0])
    while m != width(k):
        if m > width(k):
            blocks.append(("E", ("u", k), ("v", k)))
            m += 1
        else:
            blocks.append(("E", "a", ("v", k)))
            m += 2
        k += 1
    rows, c = wires(blocks)
    assert len(rows) == m
    assert binary_rank(rows + [7 << (3 * i) for i in range(k)]) == m + k
    return blocks, rows, c


def lift_nor(n, gates, x, blocks):
    a = {"E": 1, "a": 0, "b": 0, "c": 0, **dict(enumerate(bits(x, n)))}
    for i, (l, h) in enumerate(gates):
        t = int(not (a[l] or a[h]))
        a[n + i] = t
        a["r", i] = 1 - t - a[l]
        a["s", i] = 1 - t - a[h]
        a["z", i] = 1 - a["r", i] - a["s", i]
    for i in range(3 + 3 * len(gates), len(blocks)):
        a["u", i] = a["v", i] = 0
    return t, sum(
        a[v] << (3 * i + j) for i, b in enumerate(blocks) for j, v in enumerate(b)
    )


def onehot(k):
    for digits in product((1, 2, 4), repeat=k):
        yield sum(b << (3 * i) for i, b in enumerate(digits))


def test_binary():
    rng = Random(1787)
    largest = 0
    for i in range(1, 64):
        n = i + 1
        gates = [(0, 1)] + [(n + j - 1, j + 1) for j in range(1, i)]
        for _ in range(i):
            gates.append((rng.randrange(n + len(gates)), rng.randrange(n + len(gates))))
        for accept in (True, False):
            blocks, rows, _c = compile_nor(n, gates, accept)
            largest = max(largest, len(blocks))
            for x in (0, (1 << n) - 1, rng.getrandbits(n)):
                t, x1 = lift_nor(n, gates, x, blocks)
                assert all(not parity(x1 & r) for r in rows)
                assert all(
                    ((x1 >> (3 * j)) & 7).bit_count() == 1 for j in range(len(blocks))
                ) == (not accept or t == 1)
    for n, gates in [(2, [(0, 1)]), (1, [(0, 0)]), (2, [(0, 1), (0, 2)])]:
        blocks, rows, _ = compile_nor(n, gates)
        expected = {
            w for x in range(1 << n) for t, w in [lift_nor(n, gates, x, blocks)] if t
        }
        actual = {
            x for x in onehot(len(blocks)) if all(not parity(x & r) for r in rows)
        }
        assert expected == actual
        print("binary", n, gates, len(blocks), len(rows), len(actual))
    print(
        "rank checks",
        126,
        "through",
        largest,
    )


def tritgrid(n):
    return 2 * (n // 3) + n % 3


class ChoiceBody(HashBody):
    """First names are fair bits, including the powers-of-two width controls."""

    def __init__(self, n, clauses):
        if n < 3:
            raise ValueError
        self.names = n
        self.source = tuple(clauses)
        signs, _ = groups(n, self.source)
        self.field = Alphabet(n)
        self.t = max(3, n.bit_length() ** 2 - 1)
        self.width_bits = (n + 1).bit_length()
        self.q = 1 << self.width_bits
        self.D = 1 + self.t * self.field.degree
        self.r = tritgrid(n)
        self.count = (self.r + 1) * (self.q - 1)
        self.L = (4 * self.count - 1).bit_length()
        self.L += self.L % 2
        self.start = 2 * self.width_bits + self.L * self.count
        self.prefix = self.start + self.D + 1
        self.n = self.mark = self.prefix + 1
        self.addr, self.ops, self.banks = [], [], {}
        self.const = self.fresh("true")
        self.requirements = [(self.const,)]
        self.old = x = self.guess(1 << n)
        for row in self.source:
            self.require(*(x[abs(i) - 1] if i > 0 else -x[abs(i) - 1] for i in row))
        # Literal relabeling changes only the operands of fixed-size tables.
        y = tuple(-a if signs >> j & 1 else a for j, a in enumerate(x))
        letters = []
        for i in range(0, n - 2, 3):
            fs = self.flags(y[i : i + 3])
            for scale in (1, 3):
                letters.append(
                    tuple(
                        self.xors(
                            fs[w]
                            for j, w in enumerate(LETTERS)
                            if (j // scale) % 3 == u
                        )
                        for u in (1, 2)
                    )
                )
        letters.extend((a, -self.const) for a in y[n - n % 3 :])
        assert len(letters) == self.r
        w = self.width_bits
        u = tuple(range(1, 1 + w))
        v = tuple(range(1 + w, 1 + 2 * w))
        enabled = -self.lt(v, self.constant(4, w))
        offset = 1 + 2 * w
        for j in range(self.q - 1):
            t = self.digit(offset)
            offset += self.L
            for a in letters:
                b = self.digit(offset)
                offset += self.L
                ab = (
                    self.xor(self.land(a[0], b[0]), self.land(a[1], b[1])),
                    self.xor(self.land(a[0], b[1]), self.land(a[1], b[0])),
                )
                t = self.add3(t, ab)
            for bad in t:
                self.require(-enabled, -self.lt(self.constant(j, w), u), -bad)
        assert offset == 1 + self.start
        p = self.resize(x, self.field.degree)
        square = self.times(p, p)
        tag = [self.const]
        for i in range(self.t):
            if i:
                p = self.times(p, square)
            tag.extend(p)
        answer = self.prefix
        for i, name in enumerate(tag):
            answer = self.xor(answer, self.land(1 + self.start + i, name))
        self.require(-self.mark, answer)
        self.require(self.mark, -answer)
        active = set()
        for row in self.requirements:
            c = set(row)
            if not any(-a in c for a in c):
                active.update(ternary(tuple(c), self.n))
        self.base = frozenset(active)
        assert len({slot(self.n, row) for row in active}) == len(active)

    def xors(self, seq):
        t = -self.const
        for a in seq:
            t = self.xor(t, a)
        return t

    def add3(self, l, r):
        a, b = l
        c, d = r
        u, v = -self.xor(a, b), -self.xor(c, d)
        return (
            self.xors((self.land(u, c), self.land(a, v), self.land(b, d))),
            self.xors((self.land(u, d), self.land(b, v), self.land(a, c))),
        )

    def digit(self, offset):
        a = b = -self.const
        allones = self.const
        for i in range(self.L):
            loc = offset + i
            allones = self.land(allones, loc)
            zero = -self.xor(a, b)
            if i % 2:
                a, b = (
                    self.xor(a, self.land(loc, self.xor(a, b))),
                    self.xor(b, self.land(loc, self.xor(b, zero))),
                )
            else:
                a, b = (
                    self.xor(a, self.land(loc, self.xor(a, zero))),
                    self.xor(b, self.land(loc, self.xor(b, a))),
                )
        self.require(-allones)
        return a, b

    def history(self, u, v, A, mask, z):
        assert len(A) == self.count
        return (
            bits(u, self.width_bits)
            + bits(v, self.width_bits)
            + sum((bits(a, self.L) for a in A), ())
            + bits(mask, self.D)
            + (z,)
        )


def parse(p, h):
    def val(i, w):
        return sum(a << j for j, a in enumerate(h[i : i + w]))

    w = p.width_bits
    u, v = val(0, w), val(w, w)
    m = u if v >= 4 else 0
    seed = [val(2 * w + p.L * j, p.L) for j in range(p.count)]
    if (1 << p.L) - 1 in seed:
        return None
    return [
        [a % 3 for a in seed[t : t + p.r + 1]] for t in range(0, m * (p.r + 1), p.r + 1)
    ]


def works(x, rows, n, signs):
    if rows is None:
        return False
    a = [1] + encode(x, n, signs)
    return all(sum(b * c for b, c in zip(a, r, strict=True)) % 3 == 0 for r in rows)


def linear(rows, k):
    pivots = {}
    for row in rows:
        y = list(row)
        for j in range(1, k + 1):
            if y[j]:
                if j in pivots:
                    y = [(a - y[j] * b) % 3 for a, b in zip(y, pivots[j], strict=True)]
                else:
                    pivots[j] = [a * y[j] % 3 for a in y]
                    break
        else:
            if y[0]:
                return None
    x = [1] + [0] * k
    for j in sorted(pivots, reverse=True):
        x[j] = -sum(a * b for a, b in zip(x, pivots[j], strict=True)) % 3
    return x[1:]


def solve(n, clauses, rows):
    """Dead on rejecting digits. Refuse sources outside the affine test."""
    signs, ok = groups(n, clauses)
    if not ok:
        raise ValueError("not covered")
    if rows is None:
        return None
    k = n // 3
    eq = [[r[0]] + r[1::2] for r in rows]
    relations = defaultdict(list)
    for c in clauses:
        relations[tuple(sorted({(abs(a) - 1) // 3 for a in c}))].append(c)
    for key, cs in relations.items():
        dom = list(product(range(3), repeat=len(key)))

        def valid(y, key=key, cs=cs):
            x = signs ^ sum(1 << (3 * i + j) for i, j in zip(key, y, strict=True))
            return all(any((x >> (abs(a) - 1) & 1) ^ (a < 0) for a in c) for c in cs)

        pts = set(filter(valid, dom))
        if not pts:
            return None
        rem = set(dom)
        for a in dom[1:]:

            def dot(y, a=a):
                return sum(b * c for b, c in zip(y, a, strict=True)) % 3

            rhs = dot(next(iter(pts)))
            if all(dot(y) == rhs for y in pts):
                rem = {y for y in rem if dot(y) == rhs}
                r = [-rhs % 3] + [0] * k
                for j, c in zip(key, a, strict=True):
                    r[j + 1] = c
                eq.append(r)
        if rem != pts:
            raise ValueError("nonaffine")
    z = linear(eq, k)
    if z is None:
        return None
    return signs ^ sum(1 << (3 * i + a) for i, a in enumerate(z))


def read(n, trials):
    empty = ChoiceBody(n, [])
    rows = read_source(empty, trials[0])
    p = ChoiceBody(n, sorted(rows))
    h = tuple(a - 1 for _, a, _ in trials[0][: p.prefix])
    if trials != public_rows(p, None, h):
        raise ValueError("mismatched trials")
    x = solve(n, p.source, parse(p, h))
    if x is None:
        return None
    mask = sum(b << i for i, b in enumerate(h[p.start : -1]))
    return x, h[-1] ^ parity(mask & p.field.tag(x, p.t))


def run_old():
    blocks, rows, c = compile_nor(2, [(0, 1)])
    k = len(blocks)
    assert (k, len(rows)) == (6, 9)
    p = HashBody(18, cube(k, 0))
    # The edge of E between the forced anchor copies and the two gate copies.
    assert c["E"][2:] == [6, 11, 14]
    switch = rows.index((1 << 6) | (1 << 11))
    words = list(onehot(k))
    profiles = []
    mask = 1 << (c[0][0] + 1)
    for changes in ((), (switch,)):
        rhs = [(a << 1) | (j in changes) for j, a in enumerate(rows)]
        valid = [x for x in words if all(not parity((2 * x + 1) & a) for a in rhs)]
        assert [(x >> c["E"][-1]) & 1 for x in valid] == [int(not changes)] * len(valid)
        profiles.append(
            [len(valid), sorted({parity(mask & p.field.tag(x, p.t)) for x in valid})]
        )
        for z in (0, 1):
            h = p.history(len(rhs), 4, rhs + [0] * (p.q - 1 - len(rhs)), mask, z)
            trials = public_rows(p, None, h)
            assert read_source(p, trials[0]) == set(p.source)
            x = valid[0]
            b = z ^ parity(mask & p.field.tag(x, p.t))
            assert verify(p, h, b, trials[b], p.complete(h, b, [x]))
            assert not verify(p, h, 1 - b, trials[1 - b], p.complete(h, 1 - b, [x]))
    assert profiles == [[1, [0]], [3, [0, 1]]]
    print(
        "old", p.names, p.n, p.prefix, len(p.base), 8 * comb(p.n, 3), switch, profiles
    )


def header(p, m, R, mask, z):
    seed = [a % 3 for row in R for a in row]
    return p.history(m, 4, seed + [0] * (p.count - len(seed)), mask, z)


def signed():
    rng = Random(909)
    cs = 0
    for k in (1, 2, 3):
        n = 3 * k
        s = 0b010011100 & ((1 << n) - 1)
        rel = cube(k, s)
        if k == 3:
            rel += list(sum_table((0, 1, 2), 1, s))
        p = ChoiceBody(n, rel)
        assert groups(n, p.source) == (s, True)
        allwords = [x ^ s for x in onehot(k) if p.verified(x ^ s)]
        # No hash, first letter fixed, incompatible duplicate, all letters fixed.
        first = [0, 1] + [0] * (p.r - 1)
        terminal = allwords[-1]
        a = encode(terminal, n, s)
        Rfix = [[-a[2 * i]] + [int(j == 2 * i) for j in range(p.r)] for i in range(k)]
        patterns = [[], [first], [first, [1] + first[1:]], Rfix]
        mask = 2
        verdict = []
        for R in patterns:
            for z in (0, 1):
                h = header(p, len(R), R, mask, z)
                A = parse(p, h)
                calls = public_rows(p, None, h)
                hit = read(n, calls)
                brute = {
                    x: z ^ parity(p.field.tag(x, p.t) & mask)
                    for x in allwords
                    if works(x, A, n, s)
                }
                assert (hit is None) == (not brute)
                if hit is not None:
                    x, b = hit
                    assert brute[x] == b
                    assert verify(p, h, b, calls[b], p.complete(h, b, [x]))
                    assert not verify(
                        p, h, 1 - b, calls[1 - b], p.complete(h, 1 - b, [x])
                    )
                verdict.append((len(brute), len(set(brute.values()))))
        print("new", k, p.n, p.prefix, len(p.base), 8 * comb(p.n, 3), verdict[::2])
        for _ in range(50):
            x = rng.choice(allwords)
            A = [rng.randrange((1 << p.L) - 1) for j in range(p.count)]
            m = rng.randrange(k + 2)
            mask = rng.getrandbits(p.D)
            z = rng.randrange(2)
            h = p.history(m, 4, A, mask, z)
            b = z ^ parity(p.field.tag(x, p.t) & mask)
            y = [0, *p.complete(h, b, [x])]
            valid = all(any(y[abs(a)] ^ (a < 0) for a in row) for row in p.requirements)
            assert valid == works(x, parse(p, h), n, s)
            cs += 1
        seed = [0] * p.count
        seed[-1] = (1 << p.L) - 1
        bad = p.history(0, 0, seed, 0, 0)
        calls = public_rows(p, None, bad)
        assert read(n, calls) is None
        assert not verify(p, bad, 0, calls[0], p.complete(bad, 0, [terminal]))
    # A connected inconsistent pairing, and a failure of affine recognition.
    q = ChoiceBody(9, rel + list(sum_table((0, 1, 2), 2, s)))
    h = header(q, 0, [], 2, 1)
    assert read(9, public_rows(q, None, h)) is None
    assert not any(q.verified(x ^ s) for x in onehot(3))
    try:
        solve(9, cube(3, 0) + [(-1, -4, -7)], [])
    except ValueError as e:
        assert str(e) == "nonaffine"
    else:
        raise AssertionError
    print("gates vs arithmetic", cs, "refused nonaffine")


def small():
    rng = Random(123)
    for n in range(3, 13):
        for s in (0, rng.getrandbits(n)):
            assert len({tuple(encode(x, n, s)) for x in range(1 << n)}) == 1 << n
    for n in (3, 4, 5):
        p = ChoiceBody(n, [])
        for i in range(1 << n):
            # Force all digits on raw words, including 000 and 111.
            a = encode(i, n, 0)
            R = [[-b] + [int(j == t) for j in range(p.r)] for t, b in enumerate(a)]
            h = header(p, p.r, R, 0, 1)
            assert works(i, parse(p, h), n, 0)
            y = [0, *p.complete(h, 1, [i])]
            assert all(any(y[abs(v)] ^ (v < 0) for v in row) for row in p.requirements)
    # Exhaust all 256 one-block sources and all pairs surviving two rows.
    # The two coordinate coefficients and the intercept each have three values.
    live = [0] * 256
    single = live.copy()
    for R in product(list(product(range(3), repeat=3)), repeat=2):
        valid = sum(1 << x for x in range(8) if works(x, R, 3, 0))
        for F in range(256):
            count = (F & valid).bit_count()
            live[F] += count
            single[F] += count == 1
    assert all(
        live[F] == 81 * F.bit_count() and (not F or single[F]) for F in range(256)
    )
    print(
        "one block",
        len(live) * 729,
        "minimum nonempty singleton numerator",
        min(single[1:]),
    )
    count = 0
    for k in (1, 2, 3, 4, 5):
        for case in range(30):
            s = rng.getrandbits(3 * k)
            f = cube(k, s)
            if k >= 3:
                for _ in range(case % 4):
                    f += list(sum_table(rng.sample(range(k), 3), rng.randrange(3), s))
            answers = [
                x ^ s
                for x in onehot(k)
                if all(
                    any(((x ^ s) >> (abs(v) - 1) & 1) ^ (v < 0) for v in row)
                    for row in f
                )
            ]
            for m in range(k + 2):
                rows = [[rng.randrange(3) for _ in range(2 * k + 1)] for _ in range(m)]
                valid = {x for x in answers if works(x, rows, 3 * k, s)}
                x = solve(3 * k, f, rows)
                assert x in valid if valid else x is None
                count += 1
    print("affine rows and source closures", count)


def projected_words(k, rows, constants):
    """Enumerate only after the independent linear projection, then test every trit."""
    pivots = {}
    for a, d in list(zip(rows, constants, strict=True)) + [
        (7 << (3 * j), 1) for j in range(k)
    ]:
        while a and a.bit_length() - 1 in pivots:
            mask, bit = pivots[a.bit_length() - 1]
            a ^= mask
            d ^= bit
        assert a
        pivots[a.bit_length() - 1] = (a, d)
    free = sorted(set(range(3 * k)) - pivots.keys())
    assert len(free) == 2 * k - len(rows)
    for z in range(1 << len(free)):
        word = sum(((z >> t) & 1) << j for t, j in enumerate(free))
        for j, (mask, d) in sorted(pivots.items()):
            word |= (parity(mask & word) ^ d) << j
        if all((word >> (3 * i) & 7) in (1, 2, 4) for i in range(k)):
            yield word


def program_test():
    # (x or p) and (y or q), then conjoin a program bit u.
    gates = [(0, 2), (1, 3), (5, 6), (7, 7), (4, 4), (8, 9)]
    blocks, _, _ = compile_nor(5, gates)
    # Start with just the gate and anchor triples. Group the three program
    # labels with E and repad once for the common support, before setting bits.
    # Rebuild if the no-program call appended leaves.
    blocks = blocks[: 3 * len(gates) + 3]

    def renamed():
        return [tuple("E" if a in (2, 3, 4) else a for a in b) for b in blocks]

    while len(wires(renamed())[0]) != width(len(blocks)):
        k = len(blocks)
        blocks.append(
            ("E", ("u", k) if len(wires(renamed())[0]) > width(k) else "a", ("v", k))
        )
    k = len(blocks)
    rows, _ = wires(renamed())
    assert all(
        (r & -r).bit_length() - 1 < 3 * ((r.bit_length() - 1) // 3) for r in rows
    )
    counts = []
    for u, q, p in product((0, 1), repeat=3):
        phase = {2: 1 - p, 3: 1 - q, 4: 1 - u}
        offset = sum(
            phase.get(a, 0) << j for j, a in enumerate(a for b in blocks for a in b)
        )
        rhs = [parity(r & offset) for r in rows]
        valid = set(projected_words(k, rows, rhs))
        expected = set()
        for x, y in product((0, 1), repeat=2):
            t, w = lift_nor(5, gates, x + 2 * y + 4 * p + 8 * q + 16 * u, blocks)
            assert t == int((x or p) and (y or q) and u)
            if t:
                expected.add(w)
        assert valid == expected
        counts.append(len(valid))
    print("fixed supports", k, len(rows), 2 * k - len(rows), counts)


if __name__ == "__main__":
    program_test()
    test_binary()
    small()
    signed()
    run_old()
