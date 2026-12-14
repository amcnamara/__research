"""One measured support test on SingleRailSAT.file at 6c3ed0f0.

Pass the directory of EmitMountedRingWitnesses.lean outputs for byte comparison.
Without arguments, regenerate each file independently and check its recorded SHA.
The local move receives just a parsed permutation and the candidate station bits.
"""
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys


CASES = (
    ("unique", ((1, 1), (1, 1)), 1,
     "14217e9734a7740bf0c4ddc0ad6fc764a802d3c96536c2bfffa82b1fc0395aa4"),
    ("either", ((0, 1), (1, 0)), 2,
     "0be6bf1bf7401e8f97a8853d484250b45ceb642ac49fc4a2b783fe7f5d120a74"),
    ("neither", ((0, 0), (1, 1)), 0,
     "594bda403d764d630750d928e61265d6aea8904702f2b000b4c12c2dd81bb5f3"),
)


def board(clauses, x):
    return board_literals([[(1, s) for s in r] for r in clauses], {1: x})


def board_literals(clauses, source):
    """WiringSATTriples.compile, with names ordered by their last occurrence."""
    triples = [(0, 1, 2), (0, 1, 3), (0, 2, 3)]
    values = {0: 1, 1: 0, 2: 0, 3: 0}
    labels = [u for row in clauses for u, _ in row]
    for k, x in enumerate(labels):
        if x not in labels[k+1:]:
            pair = ("data", x, 1), ("data", x, 0)
            triples.append((*pair, 1))
            values[pair[0]], values[pair[1]] = source[x], 1-source[x]
    pins, gates = [], []
    for i, clause in enumerate(clauses):
        b = 0
        for j in range(len(clause)+1):
            p, n = (i, j), (i, j, "n")
            values[p], values[n] = b, 1-b
            triples.append((p, n, 1))
            if not j:
                pins.append((n, 1, 2))
            if j == len(clause):
                pins.append((p, 1, 2))
                break
            u, v, w = (("aux", i, j, k) for k in range(3))
            x, sign = clause[j]
            z = int(source[x] == sign)
            values[u], values[v], values[w] = (1-b)*z, b*z, b*(1-z)
            gates.extend(((u, v, ("data", x, 1-sign)),
                          (u, p, (i, j+1, "n")), (v, n, w)))
            b |= z
    return triples+pins+gates, values


def ring(triples, values, reverse=()):
    """WiringTripleRoutingColumns.forward, then WiringSingleRail.copies."""
    names = [v for row in triples for v in row]
    m = len(names)
    fibers = defaultdict(list)
    for i, v in enumerate(names):
        fibers[v].append(i)
    succ = {x: y for s in fibers.values() for x, y in zip(s, s[1:]+s[:1])}
    rows, data, free = [], [], []
    for i, v in enumerate(names):
        for a in range(3):
            j = 9*i+3*a
            if not values[v]:
                free.append(j)
            pair = (1-values[v], 0)
            data.extend([values[v], *(pair[::-1] if j in reverse else pair)])
            for k, key in enumerate([9*m+i, j, 9*succ[i]+a*3]):
                rows.append(tuple([key, j+1, j+2][(r-a-k) % 3] for r in range(3)))
    for i, v in enumerate(names):
        data.append(values[v])
        rows.append(tuple(9*(i//3*3+(c-i) % 3)+3*c for c in range(3)))
    rows.sort()
    assert [r[0] for r in rows] == list(range(10*m))
    inv = {r[1]: i for i, r in enumerate(rows)}
    p, t = [], []
    for i, j, k in rows:
        t.extend((0, 1, 0, 0, 1-data[i], data[i], data[j]))
        p.extend((7*i+3, 7*i, 7*i+1, 7*inv[i]+6, 7*i+2, 7*k+5, 7*j+4))
    assert sorted(p) == list(range(len(t)))
    return tuple(p), tuple(t), free


def triples_at(p):
    for i, v in enumerate(p):
        j = 4*i
        yield j, (j+4) % (4*len(p)), 4*v+1
        yield j, j+2, j+3
        yield j+1, j+2, j+3


def clauses_at(p):
    for a, b, c in triples_at(p):
        yield (a, 1), (b, 1), (c, 1)
        yield (a, 0), (b, 0)
        yield (b, 0), (c, 0)
        yield (a, 0), (c, 0)


def encode(rows):
    """HistoryCNF.serialize, one byte per tape bit for the comparison."""
    stream = bytearray()
    for row in rows:
        stream.append(1)
        for j, bit in row:
            stream.extend((1, bit))
            while j:
                stream.extend((1, j & 1))
                j >>= 1
            stream.append(0)
        stream.append(0)
    stream.append(0)
    return bytes(stream)


def parse(stream):
    it = iter(stream)
    while next(it):
        row = []
        while next(it):
            sign = next(it)
            power, j = 1, 0
            while next(it):
                j += next(it)*power
                power *= 2
            row.append((j, sign))
        yield tuple(row)
    assert next(it, None) is None


def mount(stream):
    rows = list(parse(stream))
    p = tuple(r[2][0]//4 for r in rows[::12])
    assert sorted(p) == list(range(len(p)))
    assert all(a == b for a, b in zip(rows, clauses_at(p), strict=True))
    return p, rows


def lift(t):
    return tuple(v for b in t for v in (b, b, 1-b, 0))


def loss(rows, word):
    return sum(not any(word[j] == s for j, s in row) for row in rows)


def row(p, i):
    return i, (i+1) % len(p), p[i]


def violations(p, word):
    return tuple(i for i in range(len(p)) if sum(word[j] for j in row(p, i)) != 1)


def local_block(p, word, s):
    """Return a disjoint ordered block or a singleton, including on invalid inputs."""
    active = row(p, s)
    private = s-1, s+1, p[s]-1
    center = []
    for a, i in zip(active, private, strict=True):
        cols = row(p, i)
        assert set(cols) & set(active) == {a}
        center.append(1-sum(word[x] for x in cols if x != a))
    if min(center) < 0 or sum(center) != 1:
        return (word,)
    if sum(word[i] != v for i, v in zip(active, center)) > 1:
        return (word,)
    block = []
    for switch in (None, *active):
        out = list(word)
        for i, v in zip(active, center):
            out[i] = v ^ (i == switch)
        block.append(tuple(out))
    return tuple(block)


def walsh(p, word, s):
    """Column of the clean move, including uncomputation, in units of 1/2."""
    block = local_block(p, word, s)
    if len(block) == 1:
        return {word: 2}
    k = block.index(word)
    return {w: (-1)**((j & k).bit_count()) for j, w in enumerate(block)}


def repair(p, word, s):
    return local_block(p, word, s)[0]


def count_cost(a, b):
    return sum(x != y for x, y in zip(a, b, strict=True))


def check_ball(p, t):
    """Every column has its own distinct triple of faulty rows."""
    n = len(p)
    inv = {v: i for i, v in enumerate(p)}
    columns = {tuple(sorted((j, (j-1) % n, inv[j]))): j for j in range(n)}
    assert len(columns) == n and all(len(set(key)) == 3 for key in columns)
    for key, j in columns.items():
        assert all(j in row(p, r) for r in key)
        assert all(sum(t[i] ^ (i == j) for i in row(p, r)) != 1 for r in key)
    return 1+len(columns)


def check_block(p, t, rows, s):
    block = local_block(p, t, s)
    assert len(block) == 4 and block[0] == t
    assert all(repair(p, w, s) == t for w in block)
    assert [sum(w[i] for i in row(p, s)) == 1 for w in block] == [True, False, False, False]
    assert [loss(rows, lift(w)) == 0 for w in block] == [True, False, False, False]
    U = [walsh(p, w, s) for w in block]
    for i, c in enumerate(U):
        for j, d in enumerate(U):
            assert sum(c[w]*d[w] for w in block) == 4*(i == j)
    coherent = [sum(c[w] for c in U)**2//4 for w in block]
    classical = [sum(repair(p, z, s) == w for z in block) for w in block]
    erased = [sum(c[w]**2 for c in U)//4 for w in block]
    assert coherent == classical == [4, 0, 0, 0] and erased == [1]*4
    return tuple(t[i] for i in row(p, s))

def time_weights(bits, tilted):
    # Uniform draws over bits+1 fair bits. The last bit on the short leaf is unused.
    m = 1 << bits
    count = [0]*m
    for z in range(2*m):
        t = z % m
        if tilted:
            t = m-1 if z >= m else min(t, m-2)
        count[t] += 1
    assert all(count) and sum(count) == 2*m
    return tuple(Fraction(a, 2*m) for a in count)


def every_local_case(p, s):
    # No satisfying witness is assumed in the definition of the unitary.
    # Enumerate the boundary of the three other checks before the active bits.
    tri = row(p, s)
    ext = sorted({v for j in (s-1, s+1, p[s]-1) for v in row(p, j)} - set(tri))
    count = steps = 0
    for settings in product((0, 1), repeat=len(ext)):
        base = [0]*len(p)
        for i, b in zip(ext, settings, strict=True):
            base[i] = b
        for x in product((0, 1), repeat=3):
            for i, b in zip(tri, x, strict=True):
                base[i] = b
            w = tuple(base)
            block = local_block(p, w, s)
            assert w in block and len(set(block)) == len(block)
            assert all(local_block(p, y, s) == block for y in block)
            if block[0] != w:
                assert sum(x) != 1 and count_cost(w, block[0]) == 1
                steps += 1
            count += 1
    assert steps and count == 1 << (3+len(ext))
    return count, steps


def snapshot(tag, clauses, models, digest, outdir):
    names, v = board(clauses, 0)
    expected, _, _ = ring(names, v)
    source = encode([[(1, sign) for sign in r] for r in clauses])
    stream = encode(clauses_at(expected))
    if outdir is not None:
        assert (outdir / (tag+".source")).read_bytes() == source
        received = (outdir / (tag+".file")).read_bytes()
        assert received == stream
        stream = received
    assert sha256(stream).hexdigest() == digest
    p, rows = mount(stream)
    assert p == expected
    assert (len(source), len(names), len(p), len(stream)) == (25, 26, 5460, 4553539)
    assert len(rows) == 12*len(p)
    s = 7*81+5
    assert row(p, s) == (572, 573, 740)
    trial = every_local_case(p, s)
    original = tuple(parse(source))
    choices, witnesses = [], []
    columns = []
    for x in (0, 1):
        _, a = board(clauses, x)
        program, w, free = ring(names, a)
        assert program == p
        choices.append((a, w))
        hit = loss(original, (0, x)) == 0
        assert hit == (not violations(p, w)) == (loss(rows, lift(w)) == 0)
        if hit:
            assert len(free) == 6*len(names)
            witnesses.append((a, w))
            # One reversed pair, all reversed pairs and a fixed mixed subset.
            for mask in (free[:1], free, free[::3]):
                _, y, _ = ring(names, a, set(mask))
                assert loss(rows, lift(y)) == 0 and count_cost(y, w) == 6*len(mask)
            assert check_ball(p, w) == 1+len(w)
            columns.append(check_block(p, w, rows, s))
    assert len(witnesses) == models
    gaps = []
    for a, w in choices:
        for b, target in witnesses:
            changed = sum(a[z] != b[z] for r in names for z in r)
            gap = count_cost(w, target)
            assert gap == 21*changed and (a == b or gap >= 63)
            if gap:
                gaps.append(gap)
    # Track actual amplitudes of the normalized source lift, without an old-input tag.
    outs = defaultdict(int)
    incoherent = classical = 0
    for _, w in choices:
        for y, coeff in walsh(p, w, s).items():
            outs[y] += coeff
            if loss(rows, lift(y)) == 0:
                incoherent += coeff**2
        classical += int(loss(rows, lift(repair(p, w, s))) == 0)
    coherent = sum(v*v for y, v in outs.items() if loss(rows, lift(y)) == 0)
    assert sum(v*v for v in outs.values()) == 8  # two columns at denominator two
    assert coherent == incoherent == classical == models
    # Squared denominator four for both the coherent and erased Walsh columns.
    assert (Fraction(coherent, 8), Fraction(classical, 2)) == (Fraction(models, 8), Fraction(models, 2))
    assert len(set(p)) == len(p)
    print(tag, "local", trial, "junction", columns, "changed", gaps,
          "rows", len(rows), "raw exponent", 6*len(names)-len(p))
    return len(p), len(rows), len(stream)


def first_distances(outdir):
    cases = (
        ("unit", [(1, 1)], {1: 0}, {1: 1}, 189,
         "f60c51a2f9c98626d0de63a90a577404da8449804233f8f1e93911716c94ffe4"),
        ("eitherbit", [(1, 1), (2, 1)], {1: 1, 2: 0}, {1: 1, 2: 1}, 126,
         "f04204ad09348010d0d3be21bd437c470ae4465ffc4729fdffda5bc3645ebaf7"),
    )
    for tag, r, x, y, dist, digest in cases:
        tab, a = board_literals([r], x)
        _, b = board_literals([r], y)
        p, w, _ = ring(tab, a)
        _, z, _ = ring(tab, b)
        tape = encode(clauses_at(p))
        assert sha256(tape).hexdigest() == digest
        if outdir is not None:
            assert (outdir / (tag+".file")).read_bytes() == tape
            assert (outdir / (tag+".source")).read_bytes() == encode([r])
        program, rows = mount(tape)
        assert p == program and loss(rows, lift(z)) == 0
        assert (loss(rows, lift(w)) > 0) == (tag == "unit")
        cost = sum(a[t] != b[t] for edge in tab for t in edge)
        assert count_cost(w, z) == 21*cost == dist
        assert cost == 6+3*(tag == "unit")
        print(tag, len(tape), "rows", len(rows), "distance", dist)


def main(outdir=None):
    assert len({snapshot(*case, outdir) for case in CASES}) == 1
    first_distances(outdir)
    for m in range(2, 10):
        assert time_weights(m, False)[-1] == Fraction(1, 1 << m)
        assert time_weights(m, True)[-1] == Fraction(1, 2)
    print("matched clocks and all station checks passed")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
