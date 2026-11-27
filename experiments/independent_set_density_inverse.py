"""Finite checks for branches/independent-set-density-inverse.md (Python 3)."""
from itertools import combinations, product
from random import Random


def subsets(n):
    return range(1 << n)


def members(mask):
    return (i for i in range(mask.bit_length()) if (mask >> i) & 1)


def union_masks(masks):
    value = 0
    for mask in masks:
        value |= mask
    return value


def mobius_check():
    total = 0
    for rows in product(subsets(3), repeat=3):
        unions = [union_masks(rows[i] for i in members(a)) for a in subsets(3)]
        im = max(a.bit_count() for a in subsets(3)
                 if all(rows[i] & ~unions[a ^ (1 << i)] for i in members(a)))
        gen = {u: min(a.bit_count() for a in subsets(3) if unions[a] == u)
               for u in unions}
        assert max(gen.values()) <= im
        # Indicator of equality is recovered in the incidence algebra over F2.
        expr = {}
        for u in sorted(gen, key=int.bit_count):
            mask = 1 << u
            for v, expansion in expr.items():
                if v & u == v:
                    mask ^= expansion
            expr[u] = mask
        for a, b in product(subsets(3), repeat=2):
            zeta = sum(1 << u for u in gen if unions[a] & ~u == 0)
            value = sum((expr[u] & zeta).bit_count() for u in gen if not b & u) % 2
            assert value == (not b & unions[a])
        total += 1
    return total


def marker_check():
    t = 4
    for strict in (False, True):
        rows = [sum(1 << j for j in range(t) if j > i or (not strict and j == i))
                for i in range(t)]
        accepted = {a for a in subsets(t)
                    if all(not rows[i] & (~a & ((1 << t) - 1)) for i in members(a))}
        assert accepted == {((1 << t) - 1) ^ ((1 << j) - 1) for j in range(t + 1)}
    for body_rows in product(subsets(2),repeat=t):
        for a, body in product(subsets(t), subsets(2)):
            direct = all(not ((a ^ (1 << i)) or body_rows[i] & body) for i in members(a))
            expected = a.bit_count() <= 1 and not body & union_masks(body_rows[i] for i in members(a))
            assert direct == expected
    # Fusing the endpoints in each interval forces a whole block of retained bits.
    b = 3
    total = (b + 1) * t
    prefix = [(1 << k) - 1 for k in range(total + 1)]
    keep = [i for i in range(total) if i % (b + 1) != b]
    fused = [sum(((word >> i) & 1) << j for j, i in enumerate(keep)) for word in prefix
             if all(((word >> i) ^ (word >> (i + b))) & 1 == 0 for i in range(0,total,b+1))]
    assert len(fused) == t + 1
    assert min((x ^ y).bit_count() for x, y in combinations(fused, 2)) == b


def rectangle_check():
    rng = Random(11372)
    for _ in range(160):
        n = rng.randrange(65, 91)
        bit = rng.randrange(2)
        perm = list(range(n))
        rng.shuffle(perm)
        rows = [(((1 << n) - 1) * bit) ^ (1 << perm[i]) for i in range(n)]
        for i in range(n):
            if rng.randrange(2):
                rows[i] ^= 1 << perm[(i + 1) % n]
        cols = [sum(((v >> j) & 1) << i for i,v in enumerate(rows)) for j in range(n)]
        c = max((i ^ j).bit_count() for side in (rows,cols) for i,j in combinations(side,2))
        assert n > 10*c + 1
        assert all(((v.bit_count() > n//2) == bit) and min(v.bit_count(),n-v.bit_count()) <= 4*c
                   for v in rows + cols)


def passes(word, edges):
    return all(word & edge != edge for edge in edges)


def structural_jet_check():
    rng = Random(319)
    groups = ((0,1),(2,3),(4,5))
    xsites = (6,7,8)
    group_mask = [sum(1 << i for i in group) for group in groups]
    for _ in range(24):
        defaults = {(i,j) for i,j in combinations(range(3),2) if rng.randrange(2)}
        edges = []
        missing = 0
        for i,j in defaults:
            pairs = list(product(groups[i],groups[j]))
            exceptions = {rng.choice(pairs)} if rng.randrange(2) else set()
            missing = max(missing,len(exceptions))
            edges.extend((1 << u) | (1 << v) for u,v in pairs if (u,v) not in exceptions)
        prototypes = [rng.randrange(64) for _ in xsites]
        actual = [p ^ (1 << rng.randrange(6)) for p in prototypes]
        xedges = [(1 << 6) | (1 << 7)]
        edges += xedges
        for i, site in enumerate(xsites):
            edges.extend((1 << j) | (1 << site) for j in members(actual[i]))
        truth = [0] * 512
        for y in subsets(3):
            if not passes(y << 6, xedges):
                continue
            ay = union_masks(actual[i] for i in members(y))
            py = union_masks(prototypes[i] for i in members(y))
            for active in subsets(3):
                sparse = union_masks((1 << i) | (1 << j) for i,j in defaults
                                     if active & (1 << i) and active & (1 << j))
                sparse_sites = union_masks(group_mask[i] for i in members(sparse))
                freely_active = active & ~sparse
                for s in subsets(6):
                    if s & ~sparse_sites or s & ay or not passes(s,edges):
                        continue
                    if any(not s & group_mask[i] for i in members(sparse)):
                        continue
                    assert s.bit_count() <= sparse.bit_count()*missing
                    for f in subsets(3):
                        if f & ~freely_active:
                            continue
                        free = union_masks(group_mask[i] for i in members(f))
                        center_free, actual_free = free & ~py, free & ~ay
                        fixed_ones = s | (y << 6)
                        differing = (center_free ^ actual_free) | fixed_ones
                        assert differing.bit_count() <= 3*missing + 2*y.bit_count()
                        for word in subsets(9):
                            if word & ~actual_free == fixed_ones:
                                truth[word] ^= 1
        assert truth == [int(passes(word,edges)) for word in subsets(9)]


if __name__ == '__main__':
    count = mobius_check()
    marker_check()
    rectangle_check()
    structural_jet_check()
    print(f'{count} bipartite incidence/Möbius tests, all four-site marker choices, '
          '160 near-constant rectangles and 24 exact structural jet expansions passed')
