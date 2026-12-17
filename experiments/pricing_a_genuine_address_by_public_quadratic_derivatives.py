"""Recover a measured word using derivatives before an anonymous print.

This is a test of the sufficient rank criterion on a supplied family of
old clauses. The decoder receives the quadratic and linear equations, not
the two hidden product factors, their inner dimension, or the change of
variables. It checks all candidate words.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from lifting_a_hidden_flat_in_the_address_sign_test import (
    Form, combination, dot, kernel, linear, solve, span, support, units,
)
import checking_eight_equal_gains_on_the_signed_public_diagonal as late
import reading_a_free_suffix_after_the_hidden_odd_powers as early


def upper(q):
    return sum(r << (q.n * i) for i, r in enumerate(q.rows))


def exterior_basis(fs):
    """An echelon basis with lifting coefficients."""
    basis = {}
    for j, f in enumerate(fs):
        v, mask = upper(f), 1 << j
        while v:
            k = v.bit_length() - 1
            if k not in basis:
                basis[k] = (v, mask)
                break
            a, b = basis[k]
            v ^= a
            mask ^= b
        if not v:
            raise ValueError("need independent polars")
    return dict(sorted(basis.items(), reverse=True))


def outer(n, a, b):
    return sum(b << (n * i) for i in support(a))


def relations(fs, basis):
    """All L for which J' L J has polars in this span."""
    n = fs[0].n
    keys = [i*n+j for i, j in combinations(range(n), 2)]

    def rows():
        for f, g in product(fs, repeat=2):
            a, b = f.polar, g.polar
            vals = {i*n+j: outer(n, a[i], b[j]) ^ outer(n, a[j], b[i])
                    for i, j in combinations(range(n), 2)}
            for k, (v, _) in basis.items():
                t = vals[k]
                for i in support(v):
                    vals[i] ^= t
            for k in keys:
                if vals[k]:
                    yield vals[k], 0

    return solve(n*n, rows())[1]


def entry(f, g, l, basis):
    n = f.n
    cols = [linear(g.polar, linear(l, u)) for u in f.polar]
    mask = (1 << n) - 1
    top, diag = 0, 0
    for i, row in enumerate(cols):
        diag ^= row & (1 << i)
        top ^= (row & (mask << (i+1))) << (n * i)
        for j in support(row & ((1 << i) - 1)):
            top ^= 1 << (n*j+i)
    select = 0
    for k, (v, pattern) in basis.items():
        if (top >> k) & 1:
            top ^= v
            select ^= pattern
    assert top == 0
    return select, diag, cols


def budget(fs):
    """Computes a common displacement and all forced column images.

    Finding a displacement requires only the linear parts of the
    composition identities. The constants are used AFTER that solve.
    """
    n = fs[0].n
    basis = exterior_basis(fs)
    ls = relations(fs, basis)
    data, equations = [], []
    selectors = set()
    for z in ls:
        l = [(z >> (j*n)) & ((1 << n) - 1) for j in range(n)]
        block = []
        for i, j in product(range(len(fs)), repeat=2):
            select, diag, cols = entry(fs[i], fs[j], l, basis)
            selectors.add(select)
            h = combination(fs, select)
            equations.extend((v, ((diag ^ h.lin) >> k) & 1) for k, v in enumerate(h.polar))
            block.append((i, j, h.const, cols))
        data.append(block)
    shift, residual = solve(n, equations)
    cols = []
    for block in data:
        out = [0] * len(fs)
        for i, j, c, rows in block:
            out[i] ^= (c ^ dot(linear(rows, shift), shift)) << j
        cols.extend(out)  # the L-space is transpose-closed
    return shift, residual, len(ls), span(cols), len(span(selectors))


def forced(fs, item):
    """Linear implications conditional on the rank upper bound being tight."""
    t, _, _, cols, _ = item
    n = fs[0].n
    killed = solve(len(fs), [(v, 0) for v in cols])[1]
    return [(v, dot(v, t)) for sel in killed for v in combination(fs, sel).polar if v]


def forecast(fs, checks):
    item = budget(fs)
    n = fs[0].n
    value, free = solve(n, list(checks) + forced(fs, item))
    if free:
        raise ValueError("no unique candidate obtained")
    if any(f(value) for f in fs) or any(dot(a, value) != b for a, b in checks):
        raise ValueError("bad candidate")
    return value


def invertible(rng, n):
    cols = units(n)
    if n >= 2:
        for _ in range(15*n):
            i, j = rng.sample(range(n), 2)
            cols[i] ^= cols[j]
    assert not kernel(cols)
    return cols


def concealed(m, s, rank, seed):
    # A mixed system of m^2 equations, with no labels on the two axes.
    rng = Random(seed)
    n = 2*m*s
    fs = []
    for i, j in product(range(m), repeat=2):
        rows = [0]*n
        for k in range(s):
            rows[i*s+k] = 1 << ((m+j)*s+k)
        fs.append(Form(rows, 0, int(i == j < rank)))
    # The input transformation is z -> T z + T t.
    t, cols = rng.getrandbits(n), invertible(rng, n)
    base = linear(cols, t)
    mix = invertible(rng, m*m)
    public = [combination(fs, mask).restrict(base, cols) for mask in mix]
    if rank != s:
        return public, t, None, None
    solution = sum((1 << (i*s+i)) | (1 << ((m+i)*s+i)) for i in range(s))
    eq = [(sum(((u >> i) & 1) << j for j, u in enumerate(cols)),
           ((base ^ solution) >> i) & 1) for i in range(n)]
    actual, empty = solve(n, eq)
    assert not empty and not any(f(actual) for f in public)
    # Additional random linear equations, independent on the remaining
    # two s by s blocks. They need not fix a single transformed bit.
    tests = []
    used = []
    for _ in range(80*s*s):
        u = rng.getrandbits(n)
        full, _ = solve(n, [(x, (u >> j) & 1) for j, x in enumerate(cols)])
        restricted = (full & ((1 << (s*s))-1)) | (((full >> (m*s)) & ((1 << (s*s))-1)) << (s*s))
        if len(span(used + [restricted])) > len(used):
            used.append(restricted)
            tests.append((u, dot(u, actual)))
        if len(used) == 2*s*s:
            break
    assert len(tests) == 2*s*s
    return public, t, actual, tests


def tables():
    count = Counter()
    for m, s in [(2, 1), (3, 2), (4, 2)]:
        for r in range(m+1):
            fs, t, goal, tests = concealed(m, s, r, 1881+10*m+r)
            a, rest, l, cols, out = budget(fs)
            assert a == t and not rest and l == 2*m*m and out == m*m
            expected = 2*m*r-r*r
            assert len(cols) == expected
            if r == s:
                assert forecast(fs, tests) == goal
                assert len(solve(fs[0].n, forced(fs, budget(fs)))[1]) == 2*s*s
            count[m, s, len(cols)] += 1
    print("image ranks", sorted(count))

def program(fs, checks):
    n = fs[0].n
    ops, pins = [], []
    products = {}
    for f in fs:
        for i, row in enumerate(f.rows):
            for j in support(row):
                if (i, j) not in products:
                    products[i, j] = n + len(ops)
                    ops.append(("and", i, j))
    for q in fs + [Form([0]*n, a, b) for a, b in checks]:
        names = list(support(q.lin)) + [
            products[i, j] for i, row in enumerate(q.rows) for j in support(row)]
        if not names:
            if q.const:
                raise ValueError("inconsistent")
            continue
        first, *rest = names
        for name in rest:
            ops.append(("xor", first, name))
            first = n + len(ops) - 1
        pins.append((first, q.const))
    return ops, pins


def extend(value, n, ops):
    for i, (op, a, b) in enumerate(ops):
        x, y = (value >> a) & 1, (value >> b) & 1
        value |= (x ^ y if op == "xor" else x & y) << (n+i)
    return value


def address(old, masks):
    return sum(dot((old << 1) | 1, row) << i for i, row in enumerate(masks))


def source(n, old, ops, pins, masks, pad):
    # Keep the data layout of early.make_source, with all 25 chains
    # now ranging over the actual polynomial system and all auxiliaries.
    g = 9
    start = g + early.B
    count = n + len(ops)
    true = old << (start - 1)
    clauses = list(early.group(g))
    cursor = start - 1 + n

    def wire(op, a, b=0):
        nonlocal true, cursor
        cursor += 1
        v = cursor
        if op == "and":
            clauses.extend(early.product_gate(v, a, b, pad))
            result = early.bit(true, a) & early.bit(true, b)
        elif op == "xor":
            assert abs(a) != abs(b)
            for x, y in product((1, -1), repeat=2):
                clauses.append((x*a, y*b, -x*y*v))
            result = early.bit(true, a) ^ early.bit(true, b)
        elif op == "copy":
            clauses.extend(early.ternary((v, -a), pad))
            clauses.extend(early.ternary((-v, a), pad))
            result = early.bit(true, a)
        else:
            assert op == "bit" and a in (0, 1)
            clauses.extend(early.ternary((v if a else -v,), pad))
            result = a
        true |= result << (v-1)
        assert early.bit(true, v) == result
        return v

    def total(names):
        x, *rest = names
        for y in rest:
            x = wire("xor", x, y)
        return x

    for op, a, b in ops:
        wire(op, start+a, start+b)
    for a, bit in pins:
        clauses.extend(early.ternary(((start+a) * (1 if bit else -1),), pad))
    for j in range(5):
        clauses.extend(early.ternary((-(start+count+j), g), pad))
    cursor += 5
    value = 0
    for j, tap in enumerate(early.TAPS):
        names = [start+count+j]
        for row in masks[j]:
            x = wire("bit", row & 1)
            for i in range(count):
                x = wire("xor", x, start+i) if (row >> (i+1)) & 1 else wire("copy", x)
            names.append(x)
        u = total(names)
        value |= early.bit(true, u) << j
        clauses.extend(early.ternary((u, -tap), pad))
        clauses.extend(early.ternary((-u, tap), pad))
    true |= early.X[value & 7] | ((value >> 3) << 6)
    pairs = {(i, j): wire("and", i, j) for i, j in combinations(range(1, 7), 2)}
    for row in early.constraints(6, early.X):
        y = total([j if not i else pairs[i, j] for i, j in row])
        clauses.extend(early.ternary((-y,), pad))
    assert cursor <= pad
    for i in range(cursor+1, pad+1):
        clauses.extend(early.ternary((-i,), pad))
    assert all(len({abs(a) for a in row}) == 3 and any(early.bit(true, a) for a in row)
               for row in clauses)
    return clauses, true, value, cursor


def signed():
    fs, shift, solution, tests = concealed(3, 2, 2, 1913)
    n = fs[0].n
    ops, pins = program(fs, tests)
    rng = Random(137)
    count = n + len(ops)
    masks = [[rng.getrandbits(count+1) for _ in range(5)] for _ in range(5)]
    aggregate = [linear(group, 31) for group in masks]
    # The decoder sees only the old public equations and all row sums.
    found = forecast(fs, tests)
    prediction = address(extend(found, n, ops), aggregate)
    assert [x for x in range(1 << n) if all(dot(x, a) == b for a, b in tests)
            and all(not f(x) for f in fs)] == [solution]
    assert found == solution
    old = extend(solution, n, ops)
    pad = 1 << (250+26*count).bit_length()
    generated = source(n, old, ops, pins, masks, pad)
    print("old", count, "source", generated[-1], pad, "pin count", len(pins),
          "shift", shift, "decoded", found, "predicted", prediction, flush=True)
    initial = late.PAD
    try:
        late.PAD = pad
        f, true = next(p for seed in range(400, 500)
                       if (p := late.circuit(seed, source=lambda: generated)))
    finally:
        late.PAD = initial
    size, clauses = f.full()
    perm, signed_rows = late.rename(size, clauses, Random(847))
    u, v = [late.relabel(w, perm) for w in f.pair(true)]
    assert late.satisfied(signed_rows, u, v)
    changes = [late.chord(late.high(late.H, x)) for x in late.X]
    loops = [abs(perm[f.tags[i, i]]) for i in range(8)]
    real = late.packed(u ^ v, loops)
    assert prediction == generated[2] and real == changes[prediction & 7]
    chosen = [a for a in range(256) if dot(changes[prediction & 7], a)]

    def success(word):
        return Fraction(sum(dot(a, word) for a in chosen), len(chosen))

    mean = sum(success(changes[z & 7]) for z in range(32)) / 32
    assert success(real) == 1 and mean == Fraction(9, 16)
    print("physical", size, len(signed_rows), "real", success(real), "fresh", mean)


if __name__ == "__main__":
    tables()
    signed()
