"""Old-clause consistency under proposed odd-power readings.

Adversarial verification only. One old blocker is enough for the reduced
print here. Both real words and all formal substitutions are evaluated
against every signed clause. False substitutions leave exactly the given
functional pigeonhole clauses. The degree check uses Boolean polynomials.
"""

from itertools import combinations, product
from random import Random
from unittest.mock import patch

import checking_eight_equal_gains_on_the_signed_public_diagonal as late
import reading_a_free_suffix_after_the_hidden_odd_powers as early
from testing_the_active_choice_against_a_hidden_pigeon_collision import base, graph


def cubic(n, clauses):
    """Exact dynamic degree-three closure over F2, including cancellations."""
    mons = [sum(1 << j for j in c) for d in range(4) for c in combinations(range(n), d)]
    first3 = next(i for i, x in enumerate(mons) if x.bit_count() == 3)
    index = {x: j for j, x in enumerate(mons)}
    times = [[1 << index[x | (1 << j)] for x in mons[:first3]] for j in range(n)]
    stack = []
    for row in clauses:
        val = 1
        for t in row:
            p = 0
            for i in early.ones(val):
                p ^= times[abs(t) - 1][i]
            val = p if t < 0 else val ^ p
        stack.append(val)
    rows = {}
    while stack:
        v = stack.pop()
        while v:
            i = v.bit_length() - 1
            if i in rows:
                v ^= rows[i]
            else:
                rows[i] = v
                if i < first3:
                    for tab in times:
                        p = 0
                        for j in early.ones(v):
                            p ^= tab[j]
                        stack.append(p)
                break
    return len(rows), len(mons), 0 in rows


ALL = (1 << 66) - 1
SYN = ALL ^ 3
SECOND = ALL // 3 * 2
PAIRS = [3 << (2 + 2 * z) for z in range(32)]
N = 27
PAD = 2048


def combine(columns):
    """Binary column elimination, with preimages."""
    pivots = {}
    for i, v in enumerate(columns):
        u = 1 << i
        while v:
            j = v.bit_length() - 1
            if j not in pivots:
                pivots[j] = v, u
                break
            a, b = pivots[j]
            v ^= a
            u ^= b

    def lift(v):
        u = 0
        while v:
            a, b = pivots[v.bit_length() - 1]
            v ^= a
            u ^= b
        return u

    return lift, len(pivots)


def fold(v):
    return sum(early.parity((v >> (5 * i)) & 31) << i for i in range(5))


def encoding(seed, paired):
    rng = Random(seed)
    clauses, collision = base(graph(8))
    # Old positions 1,2,3 zero, activation 4, then graph and filler positions.
    ids = list(range(5, 5 + 2 * N, 2))
    fill = [i + 1 for i in ids] + list(range(5 + 2 * N, 5 + 2 * N + 10))
    n = max(fill)
    columns = [rng.getrandbits(25) for _ in range(n + 1)]
    if paired:
        for i in ids:
            columns[i + 1] = columns[i]
    masks = [0] * (n + 1)
    if not paired:
        lift, r = combine([columns[j] for j in fill])
        assert r == 25
    for i, x in enumerate(ids):
        masks[x] = 1 << i
        if paired:
            masks[x + 1] = masks[x]
        else:
            for j in early.ones(lift(columns[x])):
                masks[fill[j]] ^= masks[x]
    anchors = fill[-10:] if paired else fill
    effect, r = combine([fold(columns[j]) for j in anchors])
    assert r == 5
    vals = [0] * (n + 1)
    vals[4] = 3
    for x in ids[::3]:
        vals[x] = 3
    for z in range(32):
        for j in early.ones(effect(z ^ fold(columns[0]))):
            vals[anchors[j]] |= PAIRS[z]
    old = [
        tuple((1 if v > 0 else -1) * ids[abs(v) - 1] for v in c)
        + ((4,) if c == collision else ())
        for c in clauses
    ]
    old.extend((-4, x if j % 3 == 0 else -x) for j, x in enumerate(ids))
    old.extend((-4, -x) for x in fill)
    old.extend(
        tuple(i * s for i, s in enumerate(signs, 1))
        for signs in product((1, -1), repeat=3)
        if signs != (1, 1, 1)
    )
    old = [t for c in old for t in early.ternary(c, n)]
    return clauses, columns, vals, masks, old


def make(seed, paired):
    graph_rows, columns, val, mask, old = encoding(seed, paired)
    g = 9
    start = g + early.B
    end = start + len(val) - 2
    rows = list(early.group(g))
    rows.extend(
        tuple(x + start - 1 if x > 0 else x - start + 1 for x in c) for c in old
    )
    V = [0] * (PAD + 1)
    M = V.copy()
    V[start : end + 1] = val[1:]
    M[start : end + 1] = mask[1:]
    n = end + 5

    def gate(kind, x, y=0):
        nonlocal n
        n += 1
        if kind == "xor":
            rows.extend(
                (s * x, t * y, -s * t * n) for s, t in product((1, -1), repeat=2)
            )
            V[n] = V[x] ^ V[y]
            M[n] = M[x] ^ M[y]
        elif kind == "and":
            assert M[x] == M[y] == 0
            rows.extend(early.product_gate(n, x, y, PAD))
            V[n] = V[x] & V[y]
        elif kind == "bit":
            rows.extend(early.ternary((n if x else -n,), PAD))
            V[n] = ALL * x
        else:
            assert kind == "copy"
            rows.extend(early.ternary((n, -x), PAD))
            rows.extend(early.ternary((-n, x), PAD))
            V[n] = V[x]
            M[n] = M[x]
        return n

    def total(names):
        x, *tail = names
        for y in tail:
            x = gate("xor", x, y)
        return x

    for j, k in enumerate(early.TAPS):
        f = end + 1 + j
        rows.extend(early.ternary((-f, g), PAD))
        shares = [f]
        for r in range(5 * j, 5 * j + 5):
            x = gate("bit", (columns[0] >> r) & 1)
            for i, c in enumerate(columns[1:], start):
                x = gate("xor", x, i) if (c >> r) & 1 else gate("copy", x)
            assert not M[x]
            shares.append(x)
        p = total(shares)
        rows.extend(early.ternary((k, -p), PAD))
        rows.extend(early.ternary((-k, p), PAD))
        V[k] = V[p]
        assert all(bool(V[k] & a) == bool(z >> j & 1) for z, a in enumerate(PAIRS))

    z = sum((V[i] & 1) << j for j, i in enumerate(early.TAPS))
    for i in (4, 5, 6):
        V[i] = 3 * ((early.X[z & 7] >> (i - 1)) & 1)
        V[i] |= sum(a for t, a in enumerate(PAIRS) if (early.X[t & 7] >> (i - 1)) & 1)
    edges = {(i, j): gate("and", i, j) for i, j in combinations(range(1, 7), 2)}
    for rel in early.constraints(6, early.X):
        p = total([j if not i else edges[i, j] for i, j in rel])
        rows.extend(early.ternary((-p,), PAD))
    assert n <= PAD
    for i in range(n + 1, PAD + 1):
        rows.extend(early.ternary((-i,), PAD))
    true = sum((v & 1) << (i - 1) for i, v in enumerate(V[1:], 1))
    return V, M, (rows, true, z, n), graph_rows


def symbolic(F, V, M):
    """Two real words and 32 pairs of substitutions sharing one formal linear part."""
    V.extend([0] * (F.last - F.n))
    M.extend([0] * (F.last - F.n))

    def get(x):
        return V[abs(x)] ^ (ALL if x < 0 else 0)

    for i, (op, args) in F.ops.items():
        a = args[0]
        if op == "fix":
            V[i] = ALL * a
        elif op == "copy":
            V[i], M[i] = get(a), M[abs(a)]
        else:
            a, b = args
            if op == "xor":
                V[i] = get(a) ^ get(b)
                M[i] = M[abs(a)] ^ M[abs(b)]
            else:
                assert op == "and" and not (M[abs(a)] or M[abs(b)])
                V[i] = get(a) & get(b)
    for p, j in F.tags.items():
        assert not (M[abs(F.base[p])] or M[abs(F.delta[p])])
        V[j] = get(F.base[p]) ^ (get(F.delta[p]) & SECOND)
    assert sum((V[i] ^ (V[i] >> 1)) & 1 for i in F.tags.values()) > 0


def check(rows, perm, V, M, graph_rows):
    """Check the symbolic restriction directly after signing and shuffling."""
    n = len(perm) - 1
    lit = [0] * (2 * n + 1)
    name = [0] * (2 * n + 1)
    for i, j in enumerate(perm[1:], 1):
        lit[j] = V[i]
        lit[-j] = V[i] ^ ALL
        name[j] = name[-j] = M[i]

    seen = set()
    for i, j, k in rows:
        assert abs(i) != abs(j) and abs(i) != abs(k) and abs(j) != abs(k)
        v = lit[i] | lit[j] | lit[k]
        assert v & 3 == 3
        if (
            (not name[i] and lit[i] & SYN == SYN)
            or (not name[j] and lit[j] & SYN == SYN)
            or (not name[k] and lit[k] & SYN == SYN)
        ):
            continue
        # The exact projection of the 27 Boolean variables to these three linear forms.
        a, b, c = name[i], name[j], name[k]
        space = {0}
        for q in early.ones(a | b | c):
            u = ((a >> q) & 1) + 2 * ((b >> q) & 1) + 4 * ((c >> q) & 1)
            space |= {z ^ u for z in space}
        bad = 0
        for e in space:
            ok = (
                (lit[i] ^ (ALL * (e & 1)))
                | (lit[j] ^ (ALL * ((e >> 1) & 1)))
                | (lit[k] ^ (ALL * (e >> 2)))
            )
            bad |= SYN & ~ok
        if bad:
            assert bad == SYN
            row = []
            for x in (i, j, k):
                assert lit[x] & SYN in (0, SYN)
                if name[x]:
                    assert name[x].bit_count() == 1
                    row.append(name[x].bit_length() * (-1 if lit[x] & SYN else 1))
                else:
                    assert lit[x] & SYN == 0
            seen.add(tuple(sorted(row, key=abs)))
    assert seen == {tuple(sorted(c, key=abs)) for c in graph_rows}
    return len(seen)


def signed(seed, paired):
    V, M, data, G = make(seed, paired)
    with patch.object(late, "PAD", PAD):
        trial = 400
        got = late.circuit(trial, source=lambda: data)
        assert got is not None
    F, true = got
    n, C = F.full()
    a, b = F.pair(true)
    assert a != b
    symbolic(F, V, M)
    assert (max(x.bit_count() for x in M) == 1) == paired
    del F, got
    perm, rows = late.rename(n, C, Random(seed))
    del C
    aa, bb = late.relabel(a, perm), late.relabel(b, perm)
    assert late.satisfied(rows, aa, bb)
    bits = aa.to_bytes((n + 7) // 8, "little"), bb.to_bytes((n + 7) // 8, "little")
    for j, i in enumerate(perm[1:], 1):
        p, t = divmod(abs(i) - 1, 8)
        assert (V[j] & 3) == (((bits[0][p] >> t) & 1) + 2 * ((bits[1][p] >> t) & 1)) ^ (
            3 if i < 0 else 0
        )
    remaining = check(rows, perm, V, M, G)
    print(
        "paired" if paired else "independent",
        seed,
        trial,
        n,
        len(rows),
        "true",
        data[2],
        "controls",
        len(PAIRS),
        "graph",
        remaining,
        "width",
        max(q.bit_count() for q in M),
        "guard",
        perm[9],
        flush=True,
    )


def test_signed_tag_masks():
    """In the extended array a negative literal can index an unrelated mask."""
    from types import SimpleNamespace

    for b, d in ((-2, 1), (1, -2)):
        f = SimpleNamespace(last=4, n=3, tags={0: 4}, base={0: b}, delta={0: d}, ops={})
        symbolic(f, [0, ALL, 0, 0], [0, 0, 0, 32])
        try:
            symbolic(f, [0, ALL, 0, 0], [0, 0, 32, 0])
        except AssertionError:
            continue
        raise AssertionError("accepted a nonconstant mask on the negative tag operand")


def runs():
    # The binary matrices have the small incidence dimensions here, below
    # the asymptotic number of transmitted rows. Check all symbolic prefixes.
    rng = Random(1876)
    verified = 0
    for r in (3, 25, 107):
        w = r + 25
        for _ in range(12):
            cols = [rng.getrandbits(r) for _ in range(w)]
            lift, rank = combine(cols)
            assert rank == r
            for _ in range(15):
                # A real input, the contribution of one literal, then a change of state.
                a, b, c = (rng.getrandbits(r) for _ in range(3))
                u, v = lift(a ^ c), lift(b)
                for x in (0, 1):
                    z = a ^ (b * x)
                    for j in early.ones(u ^ (v * x)):
                        z ^= cols[j]
                    assert z == c
                verified += 1
    print("local literal restrictions", verified, flush=True)


if __name__ == "__main__":
    from sys import argv

    test_signed_tag_masks()
    runs()
    G, _ = base(graph(8))
    result = cubic(N, G)
    assert result == (2930, 3304, False)
    # A newly refutable component at one higher order is a check
    # against assuming the degree theorem automatically applies to tiny graphs.
    assert cubic(30, base(graph(9))[0])[2]
    print("cubic", result, "next order refutes", flush=True)
    if "--full" in argv:
        signed(37, True)
        signed(38, False)
