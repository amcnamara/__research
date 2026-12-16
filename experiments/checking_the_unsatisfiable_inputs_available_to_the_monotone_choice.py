"""Exact one-sided tests on the real SAT permissions.

Codes are sets of zero permissions. The general theta algorithm is not
implemented here. Check the actual vector solution for the accepted NO,
the local hypotheses of the vector bound for hidden cliques and the
local and affine parts of the cover independently.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
from random import Random

import following_an_adaptive_monotone_query_with_all_parities_fixed as rank
from check_binary_rank_selectors_on_both_affine_sat_restrictions import decode_corner
from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions, public


def clauses(v, Z):
    return [decode_corner(v, i) for i in sorted(Z)]


def consistent(v, Z):
    # Each row is a word of length three represented on the actual variable indices.
    table = {}
    for C in clauses(v, Z):
        R = tuple(map(abs, C))
        a = table.setdefault(
            R,
            {
                sum(1 << (i - 1) for i, t in zip(R, w, strict=True) if t)
                for w in product((0, 1), repeat=3)
            },
        )
        a.remove(sum(1 << (i - 1) for i in R if -i in C))
    index = defaultdict(list)
    for R in table:
        for i in R:
            index[i].append(R)
    masks = {R: sum(1 << (i - 1) for i in R) for R in table}
    while True:
        change = False
        for R, L in table.items():
            for i in R:
                for S in index[i]:
                    if S == R:
                        continue
                    mask = masks[S] & masks[R]
                    good = {w & mask for w in table[S]}
                    bad = {w for w in L if w & mask not in good}
                    if bad:
                        L.difference_update(bad)
                        change = True
            if not L:
                return None
        if not change:
            return table


def affine(table):
    rows = {}
    for R, words in table.items():
        for u in range(1, 8):
            a = sum(1 << (j - 1) for i, j in enumerate(R) if (u >> i) & 1)
            vals = {(a & w).bit_count() & 1 for w in words}
            if len(vals) != 1:
                continue
            b = vals.pop()
            while a:
                h = a.bit_length() - 1
                if h not in rows:
                    rows[h] = (a, b)
                    break
                x, y = rows[h]
                a ^= x
                b ^= y
            else:
                if b:
                    return False
    return True


def code():
    # Lines through two nonzero binary vectors in dimension five.
    rng = Random(0)
    return [
        tuple(rng.choice((-1, 1)) * i for i in (a, b, a ^ b))
        for a, b in combinations(range(1, 32), 2)
        if a ^ b > b
    ]


def model(F):
    # A literal-by-literal certificate that every branch fails at
    # some required clause. No LP or external SAT result is used.
    if any(not C for C in F):
        return None
    if not F:
        return set()
    a = min(F, key=len)[0]
    for h in (a, -a):
        m = model([tuple(i for i in C if i != -h) for C in F if h not in C])
        if m is not None:
            return m | {h}
    return None


def linear(v, Z, whole=False):
    F = clauses(v, Z)
    assert len(
        {tuple(sorted(e)) for C in F for e in combinations(map(abs, C), 2)}
    ) == 3 * len(F)
    if not whole:
        return
    A = consistent(v, Z)
    assert len(A) == len(F) and all(len(L) == 7 for L in A.values()) and affine(A)
    # The four odd directions in a triple have denominator four.
    # The handle is coordinate 0, represented by (4,0,...,0).
    points = []
    for C in F:
        key = tuple(map(abs, C))
        vectors = []
        for w in A[key]:
            signs = {j: (1 if (w >> (j - 1)) & 1 else -1) for j in key}
            value = sum(signs[abs(i)] == (1 if i > 0 else -1) for i in C) % 2
            vec = {0: value, **{j: value * s for j, s in signs.items()}}
            assert sum(t * t for t in vec.values()) == 4 * vec[0]
            vectors.append(vec)
            points.append((signs, vec))
        assert sum(t[0] for t in vectors) == 4
    edges = 0
    for (a, p), (b, q) in combinations(points, 2):
        if any(a[j] != b[j] for j in a.keys() & b.keys()):
            assert sum(x * q.get(j, 0) for j, x in p.items()) == 0
            edges += 1
    print("exact theta", v, len(Z), len(points), edges)


def check_negative():
    F = code()
    assert len(F) == 155 and model(F) is None
    v = 31
    Z = {public(v, C) for C in F}
    A = Permissions(v)
    A.check(Z, False)
    # Every sign on many unused triples is required at the complement.
    A.check(set(range(8 * comb(v, 3))) - Z, False)
    linear(v, Z, True)
    assert 2**63 * 7**651 < 8**651
    print("pair", 8 * comb(v, 3), len(Z))


def adaptive():
    rng = Random(16122026)
    cols = [1 + 2 * rng.randrange(1 << (rank.R - 1)) for _ in range(rank.N)]
    S = rank.base()
    W = [r for _, r in rank.release(cols)]
    # Same representatives as the original test (first per signature).
    D = {}
    for u in W[0]:
        D.setdefault((u.bit_count(), rank.predicate(u)), u)
    counts = Counter()
    for x, y, z in product(D.values(), repeat=3):
        T = S | W[0][x] | W[1][y] | W[2][z]
        want = rank.predicate(x) and (rank.predicate(y) or rank.predicate(z))
        A = consistent(rank.V, T)
        has = A is not None and affine(A)
        assert has == want
        Permissions(rank.V).check(T, want)
        counts["pass" if has else "local" if A is None else "affine"] += 1
    print("adaptive", rank.N, counts)


def template(q):
    k = q + 1
    v = (2 * q - 3) * k
    F = []
    L = []
    W = {}
    for i in range(k):
        start = 1 + (2 * q - 3) * i
        C = list(range(start, start + q))
        L.append(C)
        pads = list(range(start + q, start + 2 * q - 3))
        j = min(i, q - 1)
        W.update({x: l == j for l, x in enumerate(C)})
        W.update({x: j >= l + 2 for l, x in enumerate(pads)})
        if q == 3:
            F.append(tuple(C))
        else:
            F.append((C[0], C[1], pads[0]))
            F.extend((-pads[l - 1], C[l + 1], pads[l]) for l in range(1, q - 3))
            F.append((-pads[-1], C[-2], C[-1]))
    static = len(F)
    for i, j in combinations(range(k), 2):
        for a in range(q):
            F.extend((-L[i][a], -L[j][a], b * L[i][(a + 1) % q]) for b in (-1, 1))
    bad = [row for row in F if not any(W[abs(l)] == (l > 0) for l in row)]
    assert len(bad) == 1
    assert (
        static == k * (q - 2)
        and len({tuple(sorted(map(abs, row))) for row in F[:static]}) == static
    )
    return v, F, L, W, bad[0]


def check_hidden(q):
    v, F, L, W, mistake = template(q)
    k = q + 1
    rng = Random(317 * q)
    names = rng.sample(range(1, v + 1), v)
    signs = {i: rng.choice((-1, 1)) * u for i, u in enumerate(names, 1)}

    def place(i):
        return signs[abs(i)] * (1 if i > 0 else -1)

    G = [tuple(map(place, C)) for C in F]
    Z = {public(v, C) for C in G}
    j = public(v, tuple(map(place, mistake)))
    sol = {abs(place(i)): b == (place(i) > 0) for i, b in W.items()}
    assert len(Z) == len(F)
    P = Permissions(v)
    P.check(Z, False)
    P.check(Z - {j}, True)
    # One reference occurrence per colour literal. The same local
    # table validates both ignored signs of the padding literal.
    A = consistent(v, Z)
    assert A is not None
    for C in G[: k * (q - 2)]:
        key = tuple(sorted(map(abs, C)))
        assert all(
            any(bool(w >> (abs(i) - 1) & 1) == (i > 0) for i in C) for w in A[key]
        )
    remaining = Counter(x for row in G[: k * (q - 2)] for x in row)
    for row in L:
        remaining.subtract(map(place, row))
    assert min(remaining.values()) >= 0 and sum(remaining.values()) == 2 * k * (q - 3)
    assert all(remaining[x] == remaining[-x] for x in remaining)
    wanted = {
        frozenset((-place(a), -place(b)))
        for one, two in combinations(L, 2)
        for a, b in zip(one, two, strict=True)
    }
    for row in F[k * (q - 2) :: 2]:
        R = tuple(sorted(map(abs, map(place, row))))
        i, jj = map(place, row[:2])
        assert all(
            any(bool((w >> (abs(x) - 1)) & 1) == (x > 0) for x in (i, jj)) for w in A[R]
        )
        wanted.remove(frozenset((i, jj)))
    assert not wanted and set(sol) == set(range(1, v + 1))
    b = q * comb(k, 2)
    # Any further required clauses may shrink domains or delete them.
    for _ in range(3):
        T = set(Z)
        for a in range(q):
            V = rng.sample(range(1, v + 1), 3)
            row = [V[0] if sol[V[0]] else -V[0], *V[1:]]
            T.add(public(v, row))
        B = consistent(v, T)
        assert B is None or all(B[x] <= w for x, w in A.items())
        P.check(T, False)
        P.check(T - {j}, True)
    print("hidden", v, 8 * comb(v, 3), q, len(Z), b, len(A), affine(A))


def all_minima():
    # Place the sole mistake at every signed triple. Free names outside
    # it can be signed independently to match a desired global word.
    v, F, _, W, mistake = template(3)
    old = {abs(j) for j in mistake}
    cnt = 0
    for j in range(8 * comb(v, 3)):
        row = decode_corner(v, j)
        new = {abs(i) for i in row}
        pair = dict(zip((abs(i) for i in mistake), row, strict=True))
        for i in mistake:
            if i < 0:
                pair[abs(i)] *= -1
        pair.update(dict(zip(sorted(set(W) - old), sorted(set(W) - new), strict=True)))
        values = {abs(pair[i]): w == (pair[i] > 0) for i, w in W.items()}

        def move(i, pair=pair):
            return pair[abs(i)] * (1 if i > 0 else -1)

        def wrong(C, values=values):
            return all(values[abs(i)] != (i > 0) for i in C)

        Z = [tuple(map(move, C)) for C in F]
        assert [C for C in Z if wrong(C)] == [row]
        assert public(v, row) == j
        cnt += 1
    assert cnt * 2 ** (v - 3) == 2**v * comb(v, 3)
    print("minimum supports", v, cnt, cnt * 2 ** (v - 3))


if __name__ == "__main__":
    check_negative()
    adaptive()
    for q in (3, 4, 5, 6):
        check_hidden(q)
    all_minima()
