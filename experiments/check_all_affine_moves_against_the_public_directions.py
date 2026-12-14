"""Truth-table audit of all geometric folds and the smaller implemented lists.

Use Python 3.11 or later. Bit n of a test on n variables is its constant.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

from affine_switches_in_a_public_monomial_order import mix
from choosing_an_affine_retraction_of_mixed_public_equations import low, affine_fold, candidates, restrict
from growing_product_conditions_with_a_hidden_free_choice import linear_chart


def answers(n, F):
    return {x for x in range(1 << n) if all(not sum(x & t == t for t in f) % 2 for f in F)}


def dot(a, b):
    return (a & b).bit_count() % 2


def allmoves(n, Y):
    for v in range(1, 1 << n):
        # RREF for rows where pointwise v-move would leave Y.
        span = {}
        for x in Y:
            if x ^ v in Y:
                continue
            z = (1 << n) | x
            while z:
                p = 1 << (z.bit_length()-1)
                if p not in span:
                    span[p] = z
                    break
                z ^= span[p]
            if len(span) == n+1:
                break
        if len(span) == n+1:
            continue
        free = [0]
        for i in range(n+1):
            b = 1 << i
            if b not in span:
                free += [z ^ b for z in free]
        for h in free:
            for p, k in sorted(span.items()):
                if dot(h, k):
                    h ^= p
            if dot(h, v):
                yield v, h


def public(n, R):
    for v in candidates(n, R):
        g = affine_fold(n, R, v)
        if g is not None:
            yield v, sum(g) | ((int(0 in g)) << n)


def condition(s, L, edges):
    base = {0} | {3 << i for i in range(0, s, 2)}
    F = [base]
    for i, (u, c) in enumerate(L):
        f = 1 << (s+i)
        F.append({f | (1 << j) for j in range(s) if u >> j & 1} ^ ({f} if c else set()))
    return F+[{(1 << (s+i)) | (1 << (s+j))} for i, j in edges]


def pattern(s, L, edges):
    n = s+len(L)
    for i, (u, c) in enumerate(L):
        j = 1 << (s+i)
        neighbors = {a ^ b ^ i for a, b in edges if i in (a, b) and L[a][0] != L[b][0]}
        ell = u | ((1-c) << n)
        yield j, j
        if not neighbors:
            yield j, j ^ ell
        slope = sum(1 << (k ^ 1) for k in range(s) if (u >> k) & 1)
        if sum(((slope >> k) & 3) == 3 for k in range(0, s, 2)) % 2 == c and not any(dot(t, slope) for b, (t, _) in enumerate(L) if b not in neighbors):
            yield j | slope, j
            if not neighbors:
                yield j | slope, j ^ ell


def classify(s, L, E):
    F = condition(s, L, E)
    n = s+len(L)
    Y = answers(n, F)
    A = set(allmoves(n, Y))
    B = set(pattern(s, L, E))
    return (A-B, B-A, len(Y))


def affine_view(n, seed):
    chart = mix(n, Random(seed))
    return [sum((dot(h >> 1, x) ^ (h & 1)) << j for j, h in enumerate(chart)) for x in range(1 << n)]


def subgraph(L, E, i):
    return (L[:i]+L[i+1:], [(j-int(j > i), k-int(k > i)) for j, k in E if i not in (j, k)])


def transport(n, view, M):
    inv = {v: j for j, v in enumerate(view)}
    assert len(inv) == len(view) == 1 << n
    for v, h in M:
        d = inv[view[0] ^ v]
        c = dot(h, view[0] | (1 << n))
        q = sum((dot(h, view[1 << j] ^ view[0])) << j for j in range(n))
        yield (d, q | (c << n)), v


def omit(x, i):
    return (x & ((1 << i)-1)) | ((x >> (i+1)) << i)


def all_steps(s, L, E, F, view, cnt):
    n = s+len(L)
    R = low(n, F)
    Y = answers(n, F)
    assert Y == answers(n, R)
    M = set(allmoves(n, Y))
    predicted = dict(transport(n, view, pattern(s, L, E)))
    assert M == predicted.keys()
    pub = list(public(n, R))
    assert set(pub) <= M and bool(pub) == bool(L)
    cnt["nodes"] += 1
    cnt["edges"] += len(M)
    cnt["public"] += len(pub)
    cnt["mutual"] += sum(dot(v, h2) and dot(v2, h) for v, h in M for v2, h2 in M if v != v2)
    if not L:
        assert len(Y) == 120 and len(R) == 1
        cnt["terminal"] += 1
        return
    for (v, h), w in predicted.items():
        g = {1 << i for i in range(n) if h >> i & 1} ^ ({0} if h >> n else set())
        k, R1, lift = restrict(n, R, [g])
        assert k == n-1
        C = answers(k, R1)
        image = {x ^ v if dot(x | (1 << n), h) else x for x in Y}
        assert set(map(lift, C)) == image == {x for x in Y if not dot(x | (1 << n), h)}
        i = w.bit_length()-1
        child = [omit(view[lift(j)], i) for j in range(1 << k)]
        B, A = subgraph(L, E, i-s)
        assert {child[y] for y in C} == answers(k, condition(s, B, A))
        all_steps(s, B, A, R1, child, cnt)


def tree():
    expected = [(110, 47, 80), (76, 39, 56), (69, 42, 48)]
    for edges, numbers in zip(([], [(0, 1)], [(0, 1), (0, 2), (1, 2)]), expected):
        L = ((1, 0), (2, 0), (3, 0))
        cnt = Counter()
        n = 11
        F = linear_chart(n, condition(8, L, edges), 37)
        M = set(allmoves(n, answers(n, F)))
        offered = set(public(n, low(n, F)))
        print("root", len(answers(n, F)), sorted(M), sorted(offered))
        if len(edges) == 3:
            assert (479, 53) in M-offered
            assert sum(dot(a, g) and dot(b, h) for a, h in M for b, g in M if a != b) == 4
        all_steps(8, L, edges, F, affine_view(n, 37), cnt)
        assert tuple(cnt[k] for k in ("edges", "public", "terminal")) == numbers
        print("all branches", edges, cnt)


def boundaries():
    # Rank four can miss a joint value of independent forms.
    L = ((1, 0), (2, 1))
    surplus, _, size = classify(4, L, [])
    assert (32, 104) in surplus and size == 13
    print("rank four", size, sorted(surplus))
    total = 0
    for signed in product((0, 1), repeat=3):
        for subset in range(8):
            E = [pair for j, pair in enumerate(combinations(range(3), 2)) if subset >> j & 1]
            for forms in ((1, 2, 3), (1, 2, 4)):
                L = tuple(zip(forms, signed))
                a, b, _ = classify(6, L, E)
                assert not a and not b
                total += 1
            # Complementary conditions never permit a joint activation.
            if signed[:2] != (0, 0):
                continue
            L = ((1, 0), (1, 1), (2, signed[-1]))
            a, b, _ = classify(6, L, E)
            assert not a and not b
    print("rank six distinct linear parts", total, "and 16 complementary cases")


if __name__ == "__main__":
    boundaries()
    tree()
