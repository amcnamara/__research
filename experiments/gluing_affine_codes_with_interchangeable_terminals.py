"""Exhaustive symmetric Gaussian fibers and an orbit search by grouped XOR."""

from functools import cache
from itertools import combinations, product
from random import Random

from gluing_affine_codes_using_terminal_periods import solve_span, table
from isolated_words_from_private_linear_fibers import apply, basis, combine, kernel


def recognized(f, n, w):
    assert f(w)
    ball = [w, *(w ^ (1 << i) for i in range(n)),
            *(w ^ (1 << i) ^ (1 << j) for i, j in combinations(range(n), 2))]
    edges = [[] for _ in range(n)]
    for i, j in combinations(range(n), 2):
        pair = (1 << i) ^ (1 << j)
        for sign in (0, 1):
            def swapped(x):
                return x ^ (pair if ((x >> i) ^ (x >> j) ^ sign) & 1 else 0)
            if all(f(x) == f(swapped(x)) for x in ball):
                edges[i].append((j, sign))
                edges[j].append((i, sign))
                break
    gauge = 0
    used = set()
    classes = []
    for i in range(n):
        if i in used:
            continue
        used.add(i)
        stack = [i]
        group = []
        while stack:
            v = stack.pop()
            group.append(v)
            for j, sign in edges[v]:
                if j not in used:
                    used.add(j)
                    gauge |= (((gauge >> v) ^ sign) & 1) << j
                    stack.append(j)
        classes.append(sorted(group))
    return classes, gauge


def search(f, groups, gauge, H, rhs):
    def modes(group):
        m = len(group)
        all_bits = sum(1 << i for i in group)
        single_moves = [(1 << group[0]) ^ (1 << i) for i in group]
        result = [(0, (), ()), (all_bits, (), ()),
                  (1 << group[0], single_moves, ()),
                  (all_bits ^ (1 << group[0]), single_moves, ())]
        for count in (2, 3):
            if count <= m-2:
                seed = sum(1 << i for i in group[:count])
                result.append((seed, (), single_moves[1:]))
        return result

    for pattern in product(*(modes(group) for group in groups)):
        z = gauge
        lists, free = [], []
        for seed, moves, span in pattern:
            z ^= seed
            free.extend(span)
            if moves:
                lists.append(moves)
        if not f(z):
            continue
        images = [apply(H, v) for v in free]
        Q = kernel(images, len(H))

        def project(v):
            return apply(Q, apply(H, v))

        def halves(lists):
            sums = {0: 0}
            for moves in lists:
                sums = {b ^ project(x): y ^ x for b, y in sums.items() for x in moves}
            return sums

        target = rhs ^ apply(H, z)
        wanted = apply(Q, target)
        mid = len(lists)//2
        left, right = halves(lists[:mid]), halves(lists[mid:])
        for code, x in left.items():
            if wanted ^ code in right:
                move = x ^ right[wanted ^ code]
                coeff = solve_span(images, target ^ apply(H, move))
                assert coeff is not None
                word = z ^ move ^ combine(free, coeff)
                assert f(word) and apply(H, word) == rhs
                return word
    return None


def signatures():
    checked = 0
    for n in range(3, 10):
        profiles = set()
        for k in range(n+1):
            for a, b, c, d, e in product((0, 1), repeat=5):
                M = []
                for i in range(n):
                    def entry(j):
                        if i == j:
                            return a if i < k else b
                        if i < k and j < k:
                            return c
                        return d if i >= k and j >= k else e
                    M.append(sum(entry(j) << j for j in range(n)))
                weights = {}
                symmetric = True
                for removed in range(k+1):
                    for added in range(n-k+1):
                        mask = (1 << removed)-1 | (((1 << added)-1) << k)
                        value = table(M, mask)
                        weight = k-removed+added
                        if weight in weights and weights[weight] != value:
                            symmetric = False
                            break
                        weights[weight] = value
                    if not symmetric:
                        break
                if symmetric:
                    profiles.add(tuple(w for w, x in sorted(weights.items()) if x))
                checked += 1
        expected = {(0,), (1,), (n-1,), (n,), (0, 1), (n-1, n), tuple(range(n+1)),
                    tuple(range(0, n+1, 2)), tuple(range(1, n+1, 2))}
        assert profiles == expected
    return checked


def bank_controls():
    rng = Random(8519)
    sites = list(range(12))
    rng.shuffle(sites)
    parts = [sites[:4], sites[4:9], sites[9:]]
    masks = [sum(1 << i for i in part) for part in parts]
    gauge = rng.randrange(1 << 12)

    @cache
    def f(x):
        a, b, c = [((x ^ gauge) & mask).bit_count() for mask in masks]
        return a == 1 and b % 2 == 0 and c <= 1

    w = gauge ^ (1 << parts[0][0])
    groups, g = recognized(f, 12, w)
    assert {frozenset(part) for part in groups} == {frozenset(part) for part in parts}
    supp = [x for x in range(1 << 12) if f(x)]
    checks = 0
    for _ in range(6):
        H = basis([rng.randrange(1 << 12) for _ in range(4)])
        targets = {apply(H, x) for x in supp}
        for rhs in range(1 << len(H)):
            assert (search(f, groups, g, H, rhs) is not None) == (rhs in targets)
            checks += 1
    # Many checks of rank and codimension k, with no weight-1/2 kernel word.
    k = 7
    cols = [1 << i for i in range(k)] + [(1 << i) ^ (1 << ((i+1) % k)) for i in range(k)]
    H = [sum(((b >> i)&1) << j for j, b in enumerate(cols)) for i in range(k)]
    gauge = rng.randrange(1 << (2*k))
    one = lambda x: (x ^ gauge).bit_count() == 1
    groups, g = recognized(one, 2*k, gauge ^ 1)
    assert len(groups) == 1 and len(basis(H)) == k and len(set(cols)) == 2*k
    for rhs in range(1 << k):
        got = search(one, groups, g, H, rhs)
        assert (got is not None) == ((rhs ^ apply(H, gauge)) in cols)
        checks += 1
    return checks


if __name__ == "__main__":
    tried = signatures()
    codes = bank_controls()
    print(f"{tried} anchored symmetry profiles, {codes} affine target comparisons, "
          "including a hidden signed partition and rank-seven single-class banks.")
