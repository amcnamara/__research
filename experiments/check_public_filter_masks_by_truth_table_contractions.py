"""Independent truth-table checks for the affine-identity list and its dual."""
from itertools import product, combinations_with_replacement
from math import comb

from listing_public_filter_masks_by_projecting_the_affine_identities import acquire, hits, masks
from receiving_every_projected_mask_on_the_signed_clauses import products
from separating_a_public_equation_by_affine_closure_of_its_support import Probe, read as cubic
from testing_two_minors_on_mixed_public_equations import encode, linear_chart


def truth(n, rows):
    return tuple(sum((sum((x & a) == a for a in r) % 2) << i for i, r in enumerate(rows)) for x in range(1 << n))


def direct(rows):
    H = truth(2, rows)
    # Four-bit truth table for each equation and every affine multiplier.
    V = [sum(((a >> j) & 1) << i for i, a in enumerate(H)) for j in range(len(rows))]
    forms = [sum(((b & (1+2*x)).bit_count() % 2) << x for x in range(4)) for b in range(8)]
    T = {m: set() for m in range(1, 8)}
    for a, b, c in product(forms, repeat=3):
        if (a & V[0]) ^ (b & V[1]) ^ (c & V[2]):
            continue
        for i, v in enumerate((a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c), 1):
            T[i].add(v)
    Vspan = {0}
    for r in H:
        Vspan |= {i ^ r for i in Vspan}
    return {m: len(v).bit_length()-1 for m, v in T.items() if m in Vspan}


def all_small():
    count = 0
    for f in combinations_with_replacement(range(16), 3):
        rows = [{i for i in range(4) if a >> i & 1} for a in f]
        D = direct(rows)
        assert D == dict(table_ranks(2, rows))
        for t in range(4):
            test = masks(2, rows, t, shortcut=False)[0]
            assert test == [m for m, v in D.items() if v <= t], (f, D, test)
            count += 1
    print('comparisons', count)


def reduce_word(b, w):
    while w:
        bit = w.bit_length()-1
        if bit not in b:
            return w
        w ^= b[bit]
    return 0


def span(values):
    b = {}
    for w in values:
        w = reduce_word(b, w)
        if w:
            b[w.bit_length()-1] = w
    return b


def table_ranks(n, F):
    m = len(F)
    T = truth(n, F)
    out = span(T)
    W = span(sum((2*x+1) << (j*(n+1)) for j in range(m) if v >> j & 1) for x, v in enumerate(T))
    for y in range(1, 1 << m):
        if reduce_word(out, y):
            continue
        a = sum(1 << (j*(n+1)) for j in range(m) if y >> j & 1)
        d = span(reduce_full(W, a << i) for i in range(n+1))
        yield y, len(d)


def reduce_full(b, w):
    for j in sorted(b, reverse=True):
        if w >> j & 1:
            w ^= b[j]
    return w


def virtual(n, F, y):
    m = len(F)
    T = truth(n, F)
    W = span(sum((2*x+1) << (j*(n+1)) for j in range(m) if v >> j & 1) for x, v in enumerate(T))
    a = sum(1 << (j*(n+1)) for j in range(m) if y >> j & 1)
    return [x for x in range(len(T)) if not reduce_word(W, a*(2*x+1))]


def detected(T, fiber, target):
    if not fiber:
        return False
    u = fiber[0]
    b = span(T[0] ^ T[1 << j] ^ T[x ^ u] ^ T[x ^ u ^ (1 << j)]
             for x in fiber for j in range(len(T).bit_length()-1))
    return not reduce_word(b, target)


def test_product(sign):
    rows, _ = encode(8, linear_chart(8, products(), sign), sign, sign, preserve=True)
    n, F, _, _, free = acquire(rows)
    assert n == 8 and len(F) == 5 and not free
    expected = dict(table_ranks(n, F))
    assert len(expected) == 31
    redundant = F+[F[0], F[0] ^ F[1], set()]
    more = dict(table_ranks(n, redundant))
    assert more == {mu+32*(mu & 1)+64*((mu ^ (mu >> 1)) & 1): r for mu, r in expected.items()}
    for t in (0, 1, 2, 3, 4):
        wanted = sorted(mu for mu, r in expected.items() if r <= t)
        actual, _ = masks(n, F, t)
        assert actual == wanted
        if t == 2:
            assert len(actual) == 5
            (mu, z), = hits(n, F, actual)
            assert mu == 31 and truth(n, F)[z] == 0
            print('signed product clauses, masks, sole successful mask', len(rows), actual, mu)
        assert masks(n, redundant, t)[0] == sorted(mu for mu, r in more.items() if r <= t)


def cap_test():
    # All degree-at-most-two monomials in t-1 variables plus a disjoint exception.
    for t in range(7):
        h = max(t-1, 0)
        n = h+4
        F = [{x} for x in range(1 << h) if x.bit_count() <= 2]+[{3 << h, 12 << h}]
        size = 2+comb(t, 2)
        assert size == len(F)
        T = truth(n, F)
        assert len(span(T)) == size
        W = span(sum((2*x+1) << (j*(n+1)) for j in range(size) if v >> j & 1)
                 for x, v in enumerate(T))
        # Every coordinate in the multiplier outside the first t is zero on the kernel.
        assert all(not reduce_word(W, 1 << (j*(n+1)+i)) for i in range(t, n+1) for j in range(size))
        assert masks(n, F, t)[0] == list(range(1, 1 << size))
        assert 0 not in T  # The constant-one row prevents any actual solution.
        print('rank cap, kernel dimension, masks', t, size, (1 << size)-1)


def core():
    F = [{6}, {1, 3}, {0, 1, 4, 5}, {2, 5, 8, 9, 10}]
    T = truth(4, F)
    assert [i for i, a in enumerate(T) if a == 8] == [3, 12]
    assert [i for i, a in enumerate(T) if a == 0] == [4, 11]
    assert virtual(4, F, 8) == [0, 3, 4, 7, 8, 11, 12, 15]
    assert not detected(T, [3, 12], 8)
    assert T[0] ^ T[8] ^ T[1] ^ T[9] == 8
    for target, subset in ((0, (0, 2, 8, 10)), (11, (1, 3, 5, 9, 13))):
        for bit in (1, 2, 4, 8, 16):
            total = 0
            for x in subset:
                if bit & (2*x+1):
                    total ^= T[x]
            assert total == (8 if bit & (2*target+1) else 0)
    # Directly evaluate all sixteen selectors on the pair-polars.
    for c in range(16):
        v = [(c & y).bit_count() % 2 for y in T]
        h = 0
        for x in (1, 3, 5, 9, 13):
            z = x ^ 3
            h ^= v[3]*v[x]*(v[0] ^ v[z] ^ v[1] ^ v[z ^ 1])
        assert h == c >> 3


def strict(k, sd, sign):
    n = k+4
    T = [{6}, {1, 3}, {0, 1, 4, 5}]+[{j | (16 << y)} for y in range(k) for j in (1, 2, 8)]
    q = {2, 5, 8, 9, 10}
    F = linear_chart(n, [f ^ q for f in T]+[q], sd)
    assert all(x & 1 for x, v in enumerate(truth(n, F)) if not v)
    rows, mark = encode(n, F, sign, sd, preserve=True)
    dim, G, expand, _, free = acquire(rows)
    assert n == dim and not free and len(G) == 4+3*k
    y = (1 << len(G))-1
    H = truth(n, G)
    R = [x for x, v in enumerate(H) if v == y]
    D = virtual(n, G, y)
    assert len(R) == 2 and len(D) == 8 and H.count(0) == (1 << k)+1
    assert not detected(H, R, y) and detected(H, D, y)
    assert {expand(x)[mark] for x, v in enumerate(H) if not v} == {sign}
    if k <= 2:
        assert dict(table_ranks(n, G))[y] == k+1
        for t in (k, k+1):
            assert (y in masks(n, G, t)[0]) == (t == k+1)
    z, mu, steps = Probe(n, G).solve(quick=False)
    assert mu == y and H[z] == 0
    out, b, _ = cubic(rows)
    assert b == y and out[mark] == sign
    assert all(any(out[abs(i)] == int(i > 0) for i in clause) for clause in rows)
    print('extra bits, sign, clauses, mask, full cubic steps', k, sign, len(rows), mu, steps, flush=True)


if __name__ == '__main__':
    all_small()
    for sign in (0, 1):
        test_product(sign)
    cap_test()
    core()
    for k, seed in enumerate([7, 29, 37, 3], 1):
        for sign in (0, 1):
            strict(k, seed, sign)
