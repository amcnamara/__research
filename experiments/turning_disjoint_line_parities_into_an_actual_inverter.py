"""Upward parity rounding on actual De Morgan permission inputs.

The initial bank is the only circuit allowed to see either input sign.
It reads independent line parities, then obtains every requested parity
by their linear combinations. Ordinary inversion is used only for the
shared prefix questions on total weight. Integer masks evaluate columns
of the same binary gates simultaneously.
"""

from collections import Counter
from functools import cache, reduce
from itertools import product
from operator import xor
from random import Random

from sharing_boolean_elimination_under_the_affine_permission_guard import (
    cancellation,
    check_layout,
    compile_packet_solver,
    literal_oracle,
)

POLY = {4: 7, 8: 11, 16: 19, 32: 37, 64: 67}


def plane(q):
    poly = POLY[q]

    def times(x, y):
        v = 0
        while y:
            if y & 1:
                v ^= x
            y >>= 1
            x <<= 1
            if x >= q:
                x ^= poly
        return v

    for i in range(q):
        yield [q * i + j for j in range(q)]
    for a, b in product(range(q), repeat=2):
        yield [q * x + (times(a, x) ^ b) for x in range(q)]


def layout_of(n, q):
    size = q * q
    out = []
    incidence = [[] for _ in range(n)]
    for off in range(0, n, size):
        for line in plane(q):
            group = [off + j for j in line if off + j < n]
            if not group:
                continue
            for i in group:
                incidence[i].append(len(out))
            out.append(group)
    for i, lines in enumerate(incidence):
        others = [j for l in lines for j in out[l] if j != i]
        assert len(lines) == q + 1
        assert len(set(others)) == len(others) == min(n - (i // size) * size, size) - 1
    return out, incidence


def basis(groups):
    # The circuit below charges the original independent lines as its
    # initial sketch, including both signs. Elimination is wiring advice.
    pivots = {}
    rows = []
    coeff = []
    for g in groups:
        vec = sum(1 << i for i in g)
        v, c = vec, 0
        while v:
            j = v.bit_length() - 1
            if j not in pivots:
                bit = 1 << len(rows)
                pivots[j] = (v, c ^ bit)
                rows.append(g)
                c = bit
                break
            p, e = pivots[j]
            v ^= p
            c ^= e
        coeff.append([i for i in range(len(rows)) if c >> i & 1])
    return rows, coeff


@cache
def comparators(n):
    # Bitonic sort descending, padded length a power of two.
    assert n > 0 and not n & (n - 1)
    pairs = []
    size = 2
    while size <= n:
        stride = size // 2
        while stride:
            for i in range(n):
                j = i ^ stride
                if i < j:
                    pairs.append((j, i) if i & size else (i, j))
            stride //= 2
        size *= 2
    return pairs


def unary(word, cost, name):
    out = list(word)
    n = 1 << max(0, (len(out) - 1).bit_length()) if out else 1
    out.extend([0] * (n - len(out)))
    pairs = comparators(n)
    cost[name] += 2 * len(pairs)
    for i, j in pairs:
        a, b = out[i], out[j]
        out[i], out[j] = a | b, a & b
    return out[: len(word)]


def shared_prefix(X, U, width, cost):
    wt = unary(X, cost, "initial sort")
    prefix = [U]
    n = len(X)
    levels = (n // width).bit_length()
    for bit in reversed(range(levels)):
        flag = 0
        for j, w in enumerate(prefix):
            t = ((2 * j + 1) << bit) * width
            flag |= w & (wt[t - 1] if t <= n else 0)
            cost["prefix"] += 2
        other = U ^ flag
        cost["NOT"] += 1
        prefix = [w & f for w in prefix for f in (other, flag)]
        cost["prefix"] += len(prefix)
    assert sum(prefix) == U
    return prefix


def linear(data, indices, cost):
    # One shared pair of AND/OR rails per binary XOR.
    assert indices
    cost["bank"] += 6 * (len(indices) - 1)
    return reduce(xor, (data[j] for j in indices))


def inverse(X, U, q):
    n = len(X)
    groups, incident = layout_of(n, q)
    rows, coeff = basis(groups)
    assert len(rows) <= ((n + q * q - 1) // (q * q)) * 3 ** (q.bit_length() - 1)
    cost = Counter()
    sketch = [linear(X, R, cost) for R in rows]
    parities = [linear(sketch, A, cost) for A in coeff]
    assert all(
        parities[j] == reduce(xor, (X[i] for i in g)) for j, g in enumerate(groups)
    )
    width = q + 2
    prefix = shared_prefix(X, U, width, cost)
    out = []
    for i, links in enumerate(incident):
        block = (i // (q * q)) * (q * q)
        bits = [U] + X[:block] + X[block + q * q :]
        for l in links:
            p = parities[l]
            Q = (
                [U]
                + unary([X[j] for j in groups[l] if i != j], cost, "local sorts")
                + [0]
            )
            for t in range(1, len(Q)):
                # Candidate nonroot count >= t, or it reaches t-1 while
                # the rounded count t has the right parity with root one.
                want = p if t % 2 == 0 else U ^ p
                bits.append(Q[t] | (want & Q[t - 1]))
                cost["round"] += 2
        assert len(bits) == n + q + 1
        T = unary(bits, cost, "score sorts")
        value = 0
        for j, F in enumerate(prefix):
            t = width * (j + 1)
            value |= F & (T[t - 1] if t <= len(T) else 0)
            cost["compare"] += 2
        assert value == U ^ X[i]
        out.append(value)
    print("n q rank ordinary NOTs", n, q, len(rows), cost["NOT"], flush=True)
    print("cost", dict(cost), flush=True)
    return out, cost


def test_small():
    n = 16
    count = 1 << n
    U = (1 << count) - 1
    X = [
        (U // ((1 << (2 << j)) - 1)) * (((1 << (1 << j)) - 1) << (1 << j))
        for j in range(n)
    ]
    inverse(X, U, 4)
    for q in POLY:
        G, _ = layout_of(q * q, q)
        r = len(basis(G)[0])
        # All parallel-pair unions have zero parity on every line.
        # This gives a chain at the SAME sketch, including the ends.
        for j in range(0, q + 1, 2):
            assert all(sum(i < q * j for i in g) % 2 == 0 for g in G)
        assert (q // 2).bit_length() == (q * q // (q + 2)).bit_length()
        print("complete plane, rank and depth", q, q * q, r, (q // 2).bit_length())
        assert r == 3 ** (q.bit_length() - 1)


def test_shared():
    names, layout, width, inputs, _ = check_layout()
    U = (1 << 1040) - 1
    assert literal_oracle(names, layout, inputs) == 0xCCCC
    # Include eleven extra columns for every weight bucket boundary.
    rng = Random(16)
    words = []
    for w in range(0, len(inputs) + 1, 34):
        for weight in (w - 1, w, w + 1):
            if not 0 <= weight <= len(inputs):
                continue
            for _ in range(11):
                words.append(set(rng.sample(range(len(inputs)), weight)))
    full = (1 << (1040 + len(words))) - 1
    X = [
        x | sum(1 << (1040 + j) for j, w in enumerate(words) if i in w)
        for i, x in enumerate(inputs)
    ]
    comp, cost = inverse(X, full, 32)
    print("tested", full.bit_length(), "columns")
    from math import comb

    from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions, top_proof

    x, z = 1039, 1037
    witnessed = set(layout)
    hidden = next(
        set(range(8 * t, 8 * t + 8))
        for t in range(comb(names, 3))
        if all(8 * t + j not in witnessed for j in range(8))
    )

    def clauses(j):
        return {p for p, w in zip(layout, inputs, strict=True) if not w >> j & 1}

    physical_x, physical_z = clauses(x), clauses(z)
    assert physical_x < physical_z
    verifier = Permissions(names)
    verifier.check(physical_x, True)
    verifier.check(physical_x | hidden, False)
    verifier.check(physical_z, False)
    d, _, [(H, _)] = compile_packet_solver(names, layout, [0], restore=True)
    stats = d.stats(H)
    assert (stats["binary"], stats["shared"]) == (99669, 44284)
    uses = d.cone(H)
    table = [0, U]
    for i, b in enumerate(inputs):
        table.extend((b, comp[i] & U))
    for g in range(d.offset, d.offset + 2 * len(d.parents)):
        if g not in uses:
            table.append(None)
            continue
        a, b = d.args(g)
        table.append((table[a] | table[b]) if g % 2 else (table[a] & table[b]))
    prior = d.evaluate(inputs, U)
    assert all(table[g] == prior[g] for g in uses)
    assert cancellation(d, prior, H)[:4] == (6207, 312, 99, 38)
    assert table[H] >> 1024 == 0x8000
    proof = top_proof(d, table, H, 1 << x)
    print("covered elimination proof", len(proof))
    # y agrees with x on every active permission, hence on the whole
    # inverter and H. z agrees with x on every inactive bit, hence on P.
    # (H and (P or not P)) or not-guard, with P chosen at the inner OR.
    Hxyz = (table[H] >> x & 1) * 3 | (table[H] >> z & 1) * 4
    Pxyz = 0b101
    taut = Pxyz | (7 ^ Pxyz)
    cert = Hxyz & taut
    assert all(bits & 1 and bits & 6 for bits in (Hxyz, Pxyz, taut, cert, cert | 6))
    print(
        "shared eliminator",
        stats["binary"],
        stats["shared"],
        "active negatives",
        stats["neg_input"],
    )
    # At full width P is AND of the nonlayout permissions. The ordinary
    # circuit can negate P once. For two rails charge a separate OR chain.
    off_chain = width - len(layout) - 1
    binary = sum(cost.values()) - cost["NOT"]
    # 4 permissions per packet, compare last 3 to the first by XOR.
    mismatches = 3 * len(layout) // 4
    shell = 4 * mismatches + 3
    print(
        "full binary + ordinary NOT",
        off_chain + binary + stats["binary"] + shell,
        cost["NOT"] + 1,
    )
    print("upper signed", 2 * off_chain + 2 * binary + stats["binary"] + shell)


if __name__ == "__main__":
    test_small()
    test_shared()
