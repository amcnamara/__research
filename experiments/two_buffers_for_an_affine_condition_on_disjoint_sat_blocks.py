"""Independent graph blocks, overlapping affine conditions and signed proofs.

Small exact product law. A finite four-clique test of transfer and of the
conditioning steps only, with no claimed circuit lower bound at this size.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, prod
from random import Random

from check_binary_rank_selectors_on_both_affine_sat_restrictions import (
    decode_corner,
    permission_index,
)
from reading_a_sat_word_from_a_short_negative_support import Gates
from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions
from two_independent_permission_sets_for_a_shared_linear_sketch import (
    mask,
    members,
    syndrome,
)

B = 4
V = 12 * B
N = 8 * comb(V, 3)
pairs = list(combinations(range(4), 2))
M = len(pairs)
complete = (1 << M) - 1
weights = Counter(
    mask(i for i, (a, b) in enumerate(pairs) if c[a] != c[b])
    for c in product(range(3), repeat=4)
)


def block(x, i):
    return (x >> (M * i)) & complete


def private_equations():
    # Every nonempty parity has a mixed 2 by 2 restriction on the
    # colours of one of its edges. Compute the actual worst probability.
    def bias(p):
        return sum(w for g, w in weights.items() if (p & g).bit_count() % 2)

    n = sum(weights.values())
    largest = max(max(bias(p), n - bias(p)) for p in range(1, 1 << M))
    assert 9 * largest <= 8 * n
    # A triangular change to the four private equations leaves exactly
    # the same accepted mass in the product experiment.
    p = next(p for p in range(1, 1 << M) if max(bias(p), n - bias(p)) == largest)
    want = int(bias(p) == largest)
    got = 0
    for L in product(weights, repeat=B):
        a = mask(i for i, g in enumerate(L) if (g & p).bit_count() % 2)
        target = ((1 << B) - 1) * want

        def recode(u):
            return u ^ (u >> 1)

        if recode(a) == recode(target):
            got += prod(weights[g] for g in L)
    assert got == largest**B
    print("largest single affine mass, independent product", largest, n, got, n**B)


def corrections(C, g, i):
    # Give a single representative for each possible contribution of
    # the present edges of this block.
    table = {0: 0}
    for j in members(g << (M * i)):
        table.update({v ^ C[j]: s | (1 << j) for v, s in table.items()})
    return table


def buffers(C):
    full = [corrections(C, complete, i) for i in range(B)]
    assert all(len(table) == 8 for table in full)
    target = 3
    data = {(i, g): corrections(C, g, i) for i in range(B) for g in weights}
    # At this small size allow one block for each buffer. The chosen
    # next block is the first with a column outside the current span.
    totals = Counter()
    cont = defaultdict(Counter)
    example = None
    for L in product(weights, repeat=B):
        w = prod(weights[g] for g in L)
        x = mask(i * M + j for i, g in enumerate(L) for j in members(g))
        hit = syndrome(C, x) == target
        pair = [data[i, L[i]] for i in range(2)]
        key = tuple(len(t) for t in pair)
        totals["all"] += w
        if hit:
            totals["hit"] += w
        if key != (8, 8):
            if hit:
                totals["hit and too few columns"] += w
            continue
        # This exposure event does not know the values of later blocks.
        cont[L[:2]][L[2:]] += w
        if not hit:
            continue
        totals["hit and both buffers"] += w
        x0 = pair[0][target]
        assert x0 & ~x == 0 and syndrome(C, x0) == target
        for b in range(2, B):
            clique = complete << (M * b)
            y = x0 | clique | pair[1][syndrome(C, clique)]
            # Required clauses at the blank input are a subset. The
            # second buffer cancels this clique without changing them.
            assert x0 & ~y == 0 and syndrome(C, y) == target
            assert y & ~(x & ((1 << (M * 2)) - 1) | clique) == 0
            assert block(y, b) == complete and all(
                block(y, j) in (0, complete) for j in range(2, B)
            )
            totals["ordered pairs"] += 1
            if example is None and y & ~(x0 | clique):
                example = (x, x0, y)
    assert totals["all"] == 3 ** (4 * B)
    for k, d in cont.items():
        assert len(d) == len(weights) ** (B - 2)
        assert all(w == prod(weights[g] for g in (*k, *l)) for l, w in d.items())
    assert example is not None
    print("exposures, product counts, mixed support", len(cont), dict(totals), example)
    return example


def index(*c):
    j = permission_index(V, c)
    assert tuple(sorted(c, key=abs)) == decode_corner(V, j)
    return j


def vertex(b, i, a):
    return 12 * b + 3 * i + a + 1


def programme():
    base = {
        index(*(vertex(b, i, a) for a in range(3))) for b in range(B) for i in range(4)
    }
    groups = []
    for b in range(B):
        for i, j in pairs:
            L = [
                index(-vertex(b, i, a), -vertex(b, j, a), s * vertex(b, i, (a + 1) % 3))
                for a, s in product(range(3), (-1, 1))
            ]
            groups.append(L)
    assert len(base.union(*groups)) == len(base) + 6 * B * M
    return base, groups


def actual(C, triple):
    base, groups = programme()
    P = Permissions(V)

    def positions(g):
        return base.union(*(groups[i] for i in members(g)))

    for b in range(B):
        for g in range(1 << M):
            P.check(positions(g << (M * b)), g != complete)
    sample, x, y = map(positions, triple)
    assert x < y and x <= sample
    P.check(sample, True)
    P.check(x, True)
    P.check(y, False)
    addresses = [index(1, 13, t) // 8 for t in (25, 26, 37)]
    spare = set(range(8 * addresses[2], 8 * addresses[2] + 8))
    assert not spare & positions((1 << (B * M)) - 1)
    second = x | spare
    P.check(second, False)

    D = Gates(N)
    # A huge syntactic price in negative leaves vanishes at the pruned
    # tautology. Its two branches on individual literals are supported.
    taut = D.all(D.either(g, g ^ 1) for g in D.X)

    def condition(j):
        return D.fold(
            D.xor, (D.X[gi[0]] ^ 1 for i, gi in enumerate(groups) if (C[i] >> j) & 1)
        )

    test = D.all(condition(j) ^ int(j == 2) for j in range(3))

    def mandatory(k):
        return D.any(D.X[8 * addresses[k] + i] for i in range(8))

    root = D.both(taut, D.mux(test, mandatory(0), mandatory(1)))

    # On the other hand this Boolean tautology does not have a
    # supported proof at all ones. Every name proving the first branch
    # includes the SAT-only all-false assignment test itself.
    all_false = D.all(D.X[index(*scope)] for scope in combinations(range(1, V + 1), 3))
    wrong = D.either(all_false, all_false ^ 1)

    def row(s):
        return bytearray(int(i not in s) for i in range(N))

    tbl = D.evaluate([row(s) for s in (x, y, second, sample, set())])
    assert tbl[test] & 15 == 15 and tbl[root] & 15 == 15
    assert tbl[wrong] == 31 and tbl[all_false] & 16 and not tbl[all_false] & 2
    visits = D.reachable(root, tbl)
    assert all(visits[i] or visits[i ^ 1] for i in D.X)
    assert all(v & 6 for u, v in zip(visits, tbl, strict=True) if u)
    assert not all(v & 2 for u, v in zip(visits, tbl, strict=True) if u)
    assert not all(v & 4 for u, v in zip(visits, tbl, strict=True) if u)
    print(
        "permissions, SAT/NO/NO clause counts, visited",
        N,
        len(x),
        len(y),
        len(second),
        sum(visits),
    )


if __name__ == "__main__":
    private_equations()
    rng = Random(9)
    C = [rng.randrange(1, 8) for _ in range(B * M)]
    actual(C, buffers(C))
