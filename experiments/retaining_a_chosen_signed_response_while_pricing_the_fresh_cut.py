"""Keep one real response in the exterior Fourier comparison.

This is the reduced eight-root circuit. It tests what must be kept
at a specified pair and what must be kept for the uniform exterior
average. No assumption that this exterior average describes four
measured suffixes is made.
"""

from fractions import Fraction
from itertools import product
from random import Random

import checking_eight_equal_gains_on_the_signed_public_diagonal as old

D = [old.chord(old.high(old.H, x)) for x in old.X]
SAVED, COUPLED, UNSAVED = 1, 5, 4


def coordinates():
    # In the seven outside bits place three independent differences on
    # the first coordinates of three disjoint hyperbolic pairs.
    rows = {0: 0}
    for j, dx in zip(
        (0, 2, 4), [D[i] >> 1 for i in (SAVED, COUPLED, UNSAVED)], strict=True
    ):
        assert dx not in rows
        rows.update({x ^ dx: y ^ (1 << j) for x, y in rows.items()})
    for j in (1, 3, 5, 6):
        dx = next(1 << i for i in range(7) if (1 << i) not in rows)
        rows.update({x ^ dx: y ^ (1 << j) for x, y in rows.items()})
    return [
        sum(((rows[1 << i] >> j) & 1) << i for i in range(7)) << 1 for j in range(7)
    ]


L = coordinates()


def masks(keep, linear):
    # Kept terms t_i t_(i+1), visible multiplied by t_3, and
    # one linear replacement using just the dropped coordinates.
    used = {(min(i, j), max(i, j)): 0 for i in range(8) for j in range(8)}
    terms = [(1, L[3])]
    for i in range(0, 6, 2):
        if keep >> i & 1:
            terms.append((L[i], L[i + 1]))
    for x, y in terms:
        for i, j in product(range(8), repeat=2):
            used[min(i, j), max(i, j)] ^= (x >> i) & (y >> j) & 1
    for j in range(6):
        for i in range(8):
            used[i, i] ^= (linear >> j) & (L[j] >> i) & 1
    return tuple(p for p, t in used.items() if t)


def family(keep):
    return [masks(keep, w) for w in range(64) if not (w & keep)]


def bit(m, v):
    return (m >> (abs(v) - 1) & 1) ^ (v < 0)


def evaluation(A, x):
    return sum((x >> i) & (x >> j) & 1 for i, j in A) % 2


def table(A):
    return [evaluation(A, x) for x in range(256)]


def averages(F):
    cols = [table(A) for A in F]
    # Both starting visible values and both finishing values.
    return {
        (a, b, dx): Fraction(
            sum(T[x * 2 + a] ^ T[(x ^ dx) * 2 + b] for x in range(128) for T in cols),
            128 * len(cols),
        )
        for a, b, dx in product(range(2), range(2), range(128))
    }


def pressure():
    original = family(63)
    keep = family(15)
    no_point = family(12)
    no_coupling = family(3)
    exact = averages(original)
    assert exact == averages(keep) == averages(no_point)
    other = averages(no_coupling)
    i = 0, 1, D[COUPLED] >> 1
    assert exact[i] == 0 and other[i] == Fraction(1, 2)
    failures = sum(exact[i] != other[i] for i in exact)
    assert failures > 0
    print("exterior", len(exact), "missing cross-term directions", failures, flush=True)
    return original, keep, no_point, no_coupling


def response(A, w, perm, tags):
    # The correction is on two actual positions, site 0 and root bit 0.
    return sum(bit(w, perm[tags[p]]) for p in A) % 2 ^ (
        bit(w, perm[tags[0, 0]]) & bit(w, perm[1])
    )


def signed(families):
    F, _ = old.circuit(400, source=lambda: old.make_source(0, 506))
    n, C = F.full()
    perm, rows = old.rename(n, C, Random(2356))
    print("physical", n, len(C), flush=True)
    units = {abs(perm[j]) for j in range(36, 40)}
    pads = {abs(perm[1]), abs(perm[2])}
    indices = [
        number
        for number, row in enumerate(rows)
        if any(abs(v) in units for v in row)
        and all(abs(v) in units or abs(v) in pads for v in row)
    ]
    assert len(indices) == 16
    base = old.make_source(0, 506)[0]
    assert C[: len(base)] == base
    cache = {}
    for old_bits in range(8):
        source, true, key, _ = old.make_source(old_bits, 506)
        moved = {36 + i for i in range(4) if old_bits >> i & 1}
        assert all(
            list(new) == [(-s if abs(s) in moved else s) for s in oldrow]
            for new, oldrow in zip(source, base, strict=True)
            if tuple(new) != tuple(oldrow)
        )
        assert sum(tuple(a) != tuple(b) for a, b in zip(source, base)) == 4 * len(moved)
        edits = {abs(perm[i]) for i in moved}
        R = rows.copy()
        for j in indices:
            R[j] = tuple(-s if abs(s) in edits else s for s in rows[j])
        a, b = (old.relabel(x, perm) for x in F.pair(true))
        assert old.satisfied(R, a, b)
        del R
        root = key % 8
        pair = [
            sum(bit(word, perm[F.tags[i, i]]) << i for i in range(8)) for word in (a, b)
        ]
        assert pair[0] ^ pair[1] == D[root]
        for word, x in zip((a, b), pair, strict=True):
            assert all(
                bit(word, perm[t]) == ((x >> i) & (x >> j) & 1)
                for (i, j), t in F.tags.items()
            )
        record = []
        for family_ in families:
            votes = [
                response(A, a, perm, F.tags) ^ response(A, b, perm, F.tags)
                for A in family_
            ]
            assert all(
                s
                == (
                    evaluation(A, pair[0])
                    ^ evaluation(A, pair[1])
                    ^ (root & D[root] & 1)
                )
                for A, s in zip(family_, votes, strict=True)
            )
            record.append(Fraction(sum(votes), len(votes)))
        assert record[0] == record[1] or root != SAVED
        cache[root] = record
    assert len(cache) == 8
    assert cache[SAVED][:3] == [1, 1, Fraction(1, 2)]
    assert cache[COUPLED][0:3] == [1] * 3 and cache[COUPLED][3] == Fraction(1, 2)
    assert cache[UNSAVED][1] == Fraction(1, 2)
    print(
        "actual signatures",
        *(f"{z} " + ",".join(map(str, cache[z])) for z in sorted(cache)),
        sep="\n",
        flush=True,
    )


def span(gens):
    W = {0}
    for v in gens:
        W |= {v ^ u for u in W}
    return W


def split_matrix(n, pairs, linear, demands):
    """Small exact test. The set operations implement ordinary subspace
    operations with all vectors listed here instead of pivot rows."""

    def B(x):
        u = 0
        for i, j in pairs:
            u ^= ((x >> i) & 1) << j ^ ((x >> j) & 1) << i
        return u

    inverse = {B(x): x for x in range(1 << n)}

    def omega(u, v):
        return old.parity(u & inverse[v])

    target = (span(linear) & set(inverse)) | {B(x) for x in demands}
    used = {0}
    remaining = set(inverse)
    blocks = [[], []]
    while len(remaining) > 1:
        if target <= used:
            u = min(remaining - {0})
            part = 1
        else:
            z = min(target - used)
            u = next(w for w in remaining if w ^ z in used)
            part = 0
        v = min(w for w in remaining if omega(u, w))
        blocks[part].append((u, v))
        used = span([*used, u, v])
        remaining = {w for w in remaining if not omega(u, w) and not omega(v, w)}
    assert len(blocks[0]) <= len(linear) + len(demands)

    def Q(x):
        return sum((x >> i) & (x >> j) & 1 for i, j in pairs) % 2

    def R(x, H):
        return sum(old.parity(x & u) * old.parity(x & v) for u, v in H) % 2

    residual = blocks[1]

    def diag(x):
        return Q(x) ^ R(x, blocks[0] + residual)

    ell = sum(diag(1 << i) << i for i in range(n))
    W = span(t for pair in residual for t in pair)
    T = span(linear)

    def kept(x):
        return R(x, blocks[0]) ^ old.parity(ell & x)

    products = 0
    for d in range(1 << n):
        if d in demands:
            assert all(not old.parity(d & w) for w in W)
            assert all(R(x, residual) == R(x ^ d, residual) for x in range(1 << n))
        for c in T:
            # Summing over differences of the tap-linear forms checks
            # all section pairs. The scalar phase common to both sides
            # does not affect this test.
            value = 0
            transfer = 0
            for x in range(1 << n):
                assert Q(x) == kept(x) ^ R(x, residual)
                value += (-1) ** (Q(x) ^ Q(x ^ d) ^ old.parity(c & x))
                transfer += (-1) ** (kept(x) ^ kept(x ^ d) ^ old.parity(c & x))
            assert len(W) * value == transfer * sum(
                (-1) ** old.parity(w & d) for w in W
            )
            products += 1
    return products, len(W) > 1


def small():
    rng = Random(171217)
    products = changed = 0
    for n in [4, 5, 6]:
        for _ in range(37):
            pairs = [(i, j) for i in range(n) for j in range(i) if rng.randrange(2)]
            linear = [rng.randrange(1 << n) for _ in range(rng.randrange(4))]
            demands = [rng.randrange(1 << n) for _ in range(rng.randrange(3))]
            total, moved = split_matrix(n, pairs, linear, demands)
            products += total
            changed += moved
    print(
        "singular and nonsingular checks",
        products,
        "nontrivial replacements",
        changed,
        flush=True,
    )


if __name__ == "__main__":
    small()
    signed(pressure())
