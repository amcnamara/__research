"""Hide a single old row affecting distinctness in a signed print.

Reduced chart with two effective root bits and three remaining measured
bits. The original eight-point power computation is retained before
the changed rows. This checks the paired miss calculation rather than
the law of random polynomials. Adapt the local eight-position printer.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from a_reply_on_one_of_the_affine_rows_in_the_signed_table import incidence, owners
from two_group_masks_on_the_same_incomplete_root import (
    flip,
    key,
    late,
    old,
    parity,
    row,
    transform,
)


def generate():
    C, x = old.plant(0)
    rows, true, _, _ = old.source(C, x, 713)
    # Pair 1,4 or 3,4 shares a group. Their low labels coincide on
    # one half of the completions, with different tested rows.
    labels = [[128, 6, 0], [8, 4, 1], [256, 7, 0], [0, 3, 0]]
    rng = Random(400)
    d = 8
    M, inverse = late.hidden(rng)
    R = [rng.getrandbits(d + 1) for _ in range(d * 5)]
    for i, v in enumerate(M):
        for j in range(5):
            v ^= R[5 * i + j] >> 1
        R[5 * i] ^= v << 1
        R[5 * i] ^= sum(a & 1 for a in R[5 * i : 5 * i + 5]) % 2
    forms = [(1, 0)] + [(0, 0)] * (d + 4 * late.pair_count(d))
    for j, block in enumerate(labels):
        for i, entry in enumerate(block):
            a = sum(parity(inverse[1 << l] & (entry >> 1)) << l for l in range(d))
            c = entry & 1
            rest = [(rng.getrandbits(1), rng.getrandbits(8)) for _ in range(8)]
            for e, w in rest:
                a ^= w
                c ^= e
            f = d + 1 + j * late.pair_count(d) + 9 * i
            forms[f : f + 9] = [(c, a)] + rest
    field = late.Alphabet(d)
    polys = late.data_for_forms(field, forms)
    for i in list(range(8)) + list(range(len(polys) - 80, len(polys))):
        polys[i] = [rng.randrange(256) for _ in range(3)]
    P = late.Protected(
        old.PAD, rows, d, R, polys, field, late.Schedule(field.q, [field.q] * 2)
    )
    for x, y in product(late.X, range(4)):
        z = x | (y << 6)
        p = P.raw(z)
        assert P.direct(p, positions=True) == late.high(labels, z)
        u, v, r = P.direct(p)
        assert any(u) and any(v) and r == 4
    n, rows = P.full()
    words = P.pair(true)
    del P
    perm, signed = late.rename(n, rows, Random(847))
    del rows
    return n, signed, tuple(late.relabel(a, perm) for a in words)


def recover(n, rows):
    T = old.tables(rows)
    names = sorted(owners(T))
    assert len(names) == 37
    numbering = {i: k + 1 for k, i in enumerate(names)}
    clauses = [
        tuple(numbering[abs(i)] * (1 if i > 0 else -1) for i in r)
        for r in rows
        if all(abs(i) in numbering for i in r)
    ]
    removed = {r for r in T if all(i in numbering for i in r)}
    for r in removed:
        del T[r]
    (g,) = key.guard(T)
    off, B, _ = key.projection(T, dict.fromkeys(names))
    assert off == names and len(B) == 5
    a, b = key.representatives(n, T, g, names, B, rows, removed)
    loops = incidence(n, rows)
    W = [
        sum((((a[u] ^ b[u]) >> j) & 1) << i for i, u in enumerate(loops))
        for j in range(32)
    ]
    return names, clauses, B, loops, W


def design(B, W):
    E = [v.bit_count() == 4 for v in W]
    assert sum(E) == 16
    for v in range(1, 32):
        for m in range(1, 256):
            test = [parity(m & j) for j in W]
            if test != [test[i ^ v] for i in range(32)]:
                continue
            hist = Counter((test[i], int(E[i]) + E[i ^ v]) for i in range(32))
            if not all([hist[b, j] for j in range(3)] == [4, 8, 4] for b in range(2)):
                continue
            last = v & -v
            q = [i ^ (last if v & i else 0) for i in (1, 2, 4, 8, 16) if i != last] + [
                last
            ]
            projection = [row(B, a) for a in q]
            values = [0] * 32
            for i, U in enumerate(W):
                j = sum(parity(a & i) << h for h, a in enumerate(q))
                values[j] = U
            toggles = [transform([(a >> i) & 1 for a in values]) for i in range(8)]
            print(
                "design",
                v,
                m,
                hist,
                "degree",
                max(b.bit_count() for p in toggles for b, c in enumerate(p) if c),
            )
            return m, projection, toggles
    raise AssertionError("no paired design")


def sender(clauses):
    # Input is only the localized old ternaries. Amortize the parity
    # solve across several requests in the replay.
    x = old.restore(clauses)

    def one(proj, toggles, m):
        v = sum(parity(a & x) << i for i, a in enumerate(proj))

        def mask(j):
            return sum(
                ((sum(c for i, c in enumerate(T) if not (i & ~j))) % 2) << h
                for h, T in enumerate(toggles)
            )

        return int(
            any(
                U.bit_count() == 4 and parity(U & m)
                for U in (mask(j) for j in range(v, 32, 1 << len(proj)))
            )
        )

    return one


def main():
    n, inputs, reference = generate()
    print("print", n, len(inputs), flush=True)
    names, clauses, B, loops, W = recover(n, inputs)
    m, projection, toggles = design(B, W)
    chosen = [sender(clauses)(projection[:r], toggles, m) for r in [4, 5]]
    placements = [
        [u for i, u in enumerate(loops) if b and (m >> i) & 1] for b in chosen
    ]
    a, b = reference
    assert late.satisfied(inputs, a, b)
    word = old.restore(clauses)
    assert all((a >> (i - 1)) & 1 == (word >> h) & 1 for h, i in enumerate(names))
    k = key.key(word, B)
    assert W[k].bit_count() == 4 and W[k] == sum(
        (((a ^ b) >> (i - 1)) & 1) << h for h, i in enumerate(loops)
    )
    assert all(
        sum(((a ^ b) >> (i - 1)) & 1 for i in sites) % 2 == parity(W[k] & m) * c
        for c, sites in zip(chosen, placements)
    )
    print("true placement", k, W[k], placements)
    invert = key.right_inverse(names, B)
    totals = [Counter(), Counter()]
    for i in range(32):
        target = sum(((invert[s] >> i) & 1) << j for j, s in enumerate(names))
        new = flip(clauses, target ^ word)
        assert key.key(old.restore(new), B) == i
        request = sender(new)
        for h, r in enumerate([4, 5]):
            t = request(projection[:r], toggles, m)

            def score(j, t=t):
                if W[j].bit_count() != 4:
                    return 0
                return 1 - 2 * (t & parity(W[j] & m))

            actual = score(i)
            fresh = F(sum(map(score, range(32))), 32)
            totals[h][t, actual, fresh] += 1
    for hist, target in zip(totals, [F(5, 8), F(3, 4)]):
        genuine = sum(x * c for (_, x, _), c in hist.items())
        assert genuine == 0
        matched = sum((y - x) * c for (_, x, y), c in hist.items()) / 16
        assert matched == target
        print("normalized contrast", matched, hist)


if __name__ == "__main__":
    main()
