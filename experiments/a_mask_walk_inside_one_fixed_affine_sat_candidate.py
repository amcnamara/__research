"""Execute the masking construction on a Boolean circuit, including each charged AND.

The finite trial uses complete four-name SAT, not a solver for general SAT. It
synthesizes only the used prefix-table entries, as permitted for nonuniform
circuits. The growth argument charges even the unused ones.
"""

from cmath import exp
from functools import reduce
from itertools import combinations, product
from math import pi
from random import Random

from sharing_boolean_elimination_under_the_affine_permission_guard import (
    compile_packet_solver,
    pattern,
)

N, M, Q = 32, 128, 512
BITS = Q.bit_length() - 1
E = 0x80808080
L, K = 14, 18
ADDR = (10, 11, 12, 13)
TAG = 9


def rm(dim, variables):
    """Generator rows for evaluation of distinct degree-at-most-three monomials."""
    columns = [
        sum(1 << x for x in a)
        for d in range(4)
        for a in combinations(range(variables), d)
    ]
    assert len(columns) >= dim
    return [pattern((p & c) == c for c in columns[:dim]) for p in range(1 << variables)]


CODE = rm(N, 7)
LIFT = rm(M, 10)


def signs(z):
    return [1 if (z & a).bit_count() % 2 else -1 for a in CODE]


def score(a, c):
    return sum(u * v for u, v in zip(a, c, strict=True)) % Q


def vertex_edges(size, j):
    x, y = divmod(j, size)
    ns = [j] * 8
    for e, b in product((1, -1), (0, 1)):
        ns.extend(
            (
                ((x + e * (2 * y + b)) % size) * size + y,
                x * size + ((y + e * (2 * x + b)) % size),
            )
        )
    return ns


def scalars():
    # The spectral check is numerical. This fixed list is for the replay only.
    rng = Random(19)
    r = [rng.randrange(Q) for _ in range(64)]
    bias = max(
        abs(sum(exp(2j * pi * j * x / Q) for x in r) / len(r)) for j in range(1, Q)
    )
    assert bias < 0.48
    return r, bias


def plus(a, b):
    return [(x + y) % Q for x, y in zip(a, b, strict=True)]


def walk(seed):
    rng = Random(seed)
    r, bias = scalars()
    size = 256
    assert size * size == len(r) * len(LIFT)
    # Force a carry across 255 and 0 in the first addition.
    j = rng.randrange(size * size)
    while not ((LIFT[j // len(r)].bit_count() * r[j % len(r)]) % 2):
        j = rng.randrange(size * size)
    path = []
    for _ in range(7):
        path.append(j)
        j = rng.choice(vertex_edges(size, j))
    base = [rng.randrange(Q) for _ in range(M)]
    # Put the designated positive input at one edge of a bucket.
    c = signs(E)
    shifts = {}
    for j in path:
        row, label = divmod(j, len(r))
        shifts[j] = [r[label] * ((LIFT[row] >> k) & 1) for k in range(M)]
    base[0] = (base[0] - score(plus(base, shifts[path[0]]), c) * c[0]) % Q
    return base, path, shifts, bias


def add(d, a, b):
    carry = 0
    z = []
    for x, y in zip(a, b, strict=True):
        u = d.xor(x, y)
        z.append(d.xor(u, carry))
        carry = d.join(d.meet(x, y), d.meet(u, carry))
    return z


def fixed(z, n=BITS):
    return [(z >> i) & 1 for i in range(n)]


def dot_bits(d, code, mask):
    z = fixed(-sum(mask))
    for x, v in zip(code, mask, strict=True):
        if v:
            z = add(d, z, [x if b else 0 for b in fixed(2 * v)])
    return z


def read_number(bits, table, i):
    return sum(((table[b] >> i) & 1) << j for j, b in enumerate(bits))


def equals(d, bits, v):
    return d.all(g ^ ((v >> i & 1) ^ 1) for i, g in enumerate(bits))


def e_point(i, r):
    return E | sum(((i >> j) & 1) << b for j, b in enumerate(ADDR)) | (r << L)


def windows(d, seed):
    code = [
        reduce(d.xor, (d.var(i) for i in range(N) if (r >> i) & 1), 0) for r in CODE
    ]
    a, path, shifts, bias = walk(seed)
    total = dot_bits(d, code, a)
    gens = {i: dot_bits(d, code, u) for i, u in shifts.items()}
    prefixes = {(): fixed(0)}
    for start in range(0, len(path), 3):
        p = ()
        for j in path[start : start + 3]:
            q = (*p, j)
            if q not in prefixes:
                prefixes[q] = add(d, prefixes[p], gens[j])
            p = q
    visits = [(total[1:], a, total[1:], fixed(0)[1:])]
    for start in range(0, len(path), 3):
        p = ()
        for j in path[start : start + 3]:
            p += (j,)
            a = plus(a, shifts[j])
            high = add(d, total[1:], prefixes[p][1:])
            visits.append((high, a, total[1:], prefixes[p][1:]))
        total = add(d, total, prefixes[p])
    assert len(visits) == 8
    return visits, path, bias


def make(seed):
    d, _, [(H, _)] = compile_packet_solver(4, list(range(N)), [0])
    visits, path, bias = windows(d, seed)
    reserved = d.all(d.var(k) ^ 1 for k in range(8))
    small = d.all(
        d.var(k) ^ (1 ^ (E >> k & 1)) for k in range(N) if k not in (*ADDR, L)
    )
    label = [equals(d, [d.var(j) for j in ADDR], i) for i in range(16)]
    tests = []
    for i in range(16):
        side = i % 2
        bins = visits[i // 2][0]
        center = 64 * side
        raw = d.join(equals(d, bins, center), equals(d, bins, center - 1))
        tag = d.meet(reserved, d.var(TAG) ^ (1 ^ side))
        tests.append(d.join(d.meet(raw, reserved ^ 1), d.meet(tag, label[i])))

    # Hardwire the two bits per test on the small cube before making the guards.
    e0 = [e_point(i, r) for i, r in product(range(16), range(2))]
    table = d.evaluate(
        [pattern(z >> k & 1 for z in e0) for k in range(N)], (1 << 32) - 1
    )
    guards = []
    for i, t in enumerate(tests):
        pair = table[t] >> (2 * i)
        choose = d.any(d.meet((pair >> r) & 1, d.var(L) ^ (1 ^ r)) for r in (0, 1))
        b = d.any(
            (
                d.meet(reserved, d.var(K)),
                d.meet(small, choose),
                d.all((reserved ^ 1, small ^ 1, t)),
            )
        )
        for r in (0, 1):
            gate = d.var(L) ^ (1 ^ r)
            guards.append(
                d.meet(d.join(t, d.meet(gate, b ^ 1)), d.join(t ^ 1, d.meet(gate, b)))
            )
    root = d.meet(
        H,
        d.any(
            d.meet(label[i], d.join(guards[2 * i], guards[2 * i + 1]))
            for i in range(16)
        ),
    )
    return d, H, root, tests, guards, e0, visits, path, bias


def words():
    perms = []
    for a in range(16):
        mask = 0
        for j, scope in enumerate(combinations(range(4), 3)):
            v = sum(((a >> u) & 1) << (2 - k) for k, u in enumerate(scope))
            mask |= 1 << (8 * j + (7 ^ v))
        perms.append(mask)
    assert perms[0] == E
    complete = []
    for a in range(256):
        x = 0
        for j in range(32):
            x |= (1 ^ (a >> (2 * (j // 8) + (j % 8).bit_count() % 2) & 1)) << j
        complete.append(x)
    return perms, complete


def actual(d, points):
    return d.evaluate(
        [pattern(x >> k & 1 for x in points) for k in range(N)], (1 << len(points)) - 1
    )


def force_opposite(d, table, points):
    """Disjoint test inputs, one logical signal changed on each."""
    altered = table[: d.offset]
    for j, (a, b) in enumerate(d.parents):
        g = d.offset + 2 * j
        v = (altered[a] & altered[b]) ^ points.get(g, 0)
        altered.extend((v, v ^ table[1]))
    return altered


def all_inputs(d, H, root, perms):
    """Ask Z3 for a single counterexample on the entire 32-bit cube."""
    import z3

    signals = [z3.BoolVal(False), z3.BoolVal(True)]
    variables = [z3.Bool(f"perm_{i}") for i in range(N)]
    for x in variables:
        signals.extend((x, z3.Not(x)))
    for a, b in d.parents:
        g = z3.And(signals[a], signals[b])
        signals.extend((g, z3.Not(g)))
    sat = z3.Or(
        [
            z3.And([x for j, x in enumerate(variables) if mask >> j & 1])
            for mask in perms
        ]
    )
    complete = z3.And(
        [
            z3.Or(z3.And(group), z3.And([z3.Not(u) for u in group]))
            for j, p in product(range(4), range(2))
            for group in [
                [variables[8 * j + b] for b in range(8) if b.bit_count() % 2 == p]
            ]
        ]
    )
    solver = z3.Solver()
    solver.set(timeout=50000)
    solver.add(
        z3.Or(
            signals[root] != signals[H],
            z3.And(
                [variables[j] for j in range(N) if E >> j & 1] + [z3.Not(signals[H])]
            ),
            z3.And(signals[H], z3.Not(sat)),
            z3.And(complete, sat, z3.Not(signals[root])),
        )
    )
    status = solver.check()
    assert status == z3.unsat, status


def audit(seed):
    d, H, root, tests, guards, e0, visits, path, bias = make(seed)
    pos = actual(d, e0)
    assert pos[H] == pos[root] == pos[1]
    for batch, ls in ((2, tests), (1, guards)):
        fault = {g & ~1: ((1 << batch) - 1) << (i * batch) for i, g in enumerate(ls)}
        assert len(fault) == len(ls) and min(fault) >= d.offset
        alt = force_opposite(d, pos, fault)
        assert alt[root] == 0 and alt[H] == pos[1]

    rng = Random(seed)
    perms, complete = words()
    all_inputs(d, H, root, perms)
    randoms = [rng.randrange(1 << N) for _ in range(512)]
    # Negative cube checks, including both sides of every address.
    tags = [
        (r << L) | (k << K) | (t << TAG) | (e_point(i, 0) & ~E)
        for i, r, k, t in product(range(16), range(2), range(2), range(2))
    ]
    negs = [rng.randrange(1 << N) & ~(255 << (8 * (j % 4))) for j in range(8192)] + tags
    corpus = complete + e0 + randoms + negs
    table = actual(d, corpus)
    truth = pattern(any(x & m == m for m in perms) for x in corpus)
    assert table[H] == table[root]
    assert table[H] & ~truth == 0
    assert (table[H] ^ truth) & ((1 << len(complete)) - 1) == 0
    negative = table[1] ^ truth
    tag_filter = ((1 << len(tags)) - 1) << (len(corpus) - len(tags))
    assert not (tag_filter & truth)
    for ls in (guards, tests):
        tr = [table[g] & tag_filter for g in ls]
        assert len(set(tr)) == len(ls) and all(tr)

    # Exact maximal witnesses over this corpus. Every terminal at the
    # opposite literal has an ordinary loss, all these outputs are false at x.
    def all_match(signal):
        return all(
            signal & negative & table[d.var(j) ^ side]
            for j, side in product(range(N), range(2))
        )

    both = [g for g in tests if all_match(table[g]) and all_match(table[g ^ 1])]
    for i, g in enumerate(tests):
        if g in both:
            for r in (0, 1):
                k = guards[2 * i + r]
                assert k % 2 == 0 and all(all_match(table[j]) for j in d.args(k))
                assert not table[k] & table[d.var(L) ^ r]

    carry = wrap = 0
    for i, z in enumerate(corpus[:800]):
        c = signs(z)
        for j, (bits, w, u, v) in enumerate(visits):
            b = read_number(bits, table, i)
            hi = read_number(u, table, i) + read_number(v, table, i)
            assert b == hi % 256
            exact = score(w, c) // 2
            assert (exact - b) % 256 in (0, 1)
            carry += exact != b
            wrap += b == 255 and exact == 0
            if z & 255:
                for side in (0, 1):
                    test = tests[2 * j + side]
                    assert bool(table[test] >> i & 1) == (
                        (b - 64 * side + 1) % 256 <= 1
                    )
    assert wrap > 0 and len(both) == len(tests) == 16
    print("seed, path, scalar bias", seed, path, round(bias, 4))
    print(
        "visits, carry, wrap, dual, opposite losses per witness",
        6400,
        carry,
        wrap,
        len(both),
        len(both),
    )
    print(
        "complete hits, H hits, sensitive",
        sum(any(x & m == m for m in perms) for x in complete),
        table[H].bit_count(),
        len(e0),
        d.stats(root),
    )
    return carry, wrap, len(both)


if __name__ == "__main__":
    print([audit(seed) for seed in (37, 38)])
