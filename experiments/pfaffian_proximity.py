"""Finite tests of complementary-minor proximity and group-label filtering."""

from itertools import combinations
from math import comb
from random import Random


def subsets(mask):
    part = mask
    while part:
        yield part
        part = (part - 1) & mask
    yield 0


def pfaffians(rows):
    values = [1] + [0] * ((1 << len(rows)) - 1)
    for mask in range(1, len(values)):
        if mask.bit_count() & 1:
            continue
        vertex = mask & -mask
        candidates = rows[vertex.bit_length() - 1] & (mask ^ vertex)
        while candidates:
            mate = candidates & -candidates
            values[mask] ^= values[mask ^ vertex ^ mate]
            candidates ^= mate
    return values


def make_rows(size, edges):
    rows = [0] * size
    for i, j in edges:
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return rows


def rank_insert(basis, vector):
    while vector:
        i = vector.bit_length() - 1
        if i not in basis:
            basis[i] = vector
            return
        vector ^= basis[i]


def quotient_maps(values, forbidden, candidate):
    """Compose binary quotients to separate a proposed value from all forbidden ones."""
    ambient = 1 << max(values, default=0).bit_length()
    images = list(range(ambient))
    dimension = ambient.bit_length() - 1
    while dimension > (len(forbidden) + 1).bit_length() - 1:
        differences = {images[y] ^ images[candidate] for y in forbidden}
        killed = next(v for v in range(1, 1 << dimension) if v not in differences)
        top = 1 << (killed.bit_length() - 1)
        def project(v):
            if v & top:
                v ^= killed
            return ((v >> 1) & -top) | (v & (top - 1))
        images = [project(v) for v in images]
        dimension -= 1
    assert all(images[y] != images[candidate] for y in forbidden)
    return images


def main():
    rng = Random(175903)
    identities = thresholds = faces = pattern_checks = quotient_checks = 0
    for case in range(112):
        n = 3 + case % 7
        rows = make_rows(n, [(i, j) for i, j in combinations(range(n), 2)
                             if rng.randrange(2)])
        pf = pfaffians(rows)
        masks = range(1 << n)
        costs = [rng.choice([-8, -5, -1, 0, 0, 1, 5, 8]) for _ in range(n)]
        costs_by_set = [sum(w for i, w in enumerate(costs) if s >> i & 1) for s in masks]
        feasible = [s for s in masks if pf[s]]
        base = min(feasible, key=costs_by_set.__getitem__)
        chart = make_rows(n, [(i, j) for i, j in combinations(range(n), 2)
                              if pf[base ^ (1 << i) ^ (1 << j)]])
        pivot_pf = pfaffians(chart)
        assert all(pivot_pf[s] == pf[s ^ base] for s in masks)
        flip_cost = [(-w if base >> i & 1 else w) for i, w in enumerate(costs)]
        pruned = make_rows(n, [(i, j) for i, j in combinations(range(n), 2)
                               if chart[i] >> j & 1 and flip_cost[i] + flip_cost[j] == 0])
        face_pf = pfaffians(pruned)
        assert all(bool(face_pf[s]) == bool(pf[base ^ s] and
                   costs_by_set[base ^ s] == costs_by_set[base]) for s in masks)
        faces += 1

        k = 1 + case % 4
        labels = [rng.randrange(1 << k) for _ in range(n)]
        signatures = [0] * (1 << n)
        label_types = sorted(set(labels))
        patterns = [0] * (1 << n)
        for s in range(1, 1 << n):
            v = s & -s
            a = labels[v.bit_length() - 1]
            signatures[s] = signatures[s ^ v] ^ a
            patterns[s] = patterns[s ^ v] ^ (1 << label_types.index(a))
        for b in range(1 << k):
            actual = any(face_pf[s] and signatures[s] == b for s in masks)
            sparse = any(face_pf[s] and signatures[s] == b and patterns[s].bit_count() <= 2*k
                         for s in masks)
            assert sparse == actual
            pattern_checks += 1

        forbidden = set(rng.sample(range(1 << k), rng.randrange(1 << k)))
        allowed = [s for s in feasible if signatures[s] not in forbidden]
        p = (len(forbidden) + 1).bit_length() - 1
        if allowed:
            optimum = min(costs_by_set[s] for s in allowed)
            assert any(costs_by_set[s] == optimum and (s ^ base).bit_count() <= 2*p
                       for s in allowed)
        for y in set(range(1 << k)) - forbidden:
            quotient_maps(range(1 << k), forbidden, y)
            quotient_checks += 1

        d = case % 4
        monomials = [m for m in masks if m.bit_count() <= d]
        terms = rng.sample(monomials, min(9, len(monomials)))
        f = [sum(s & m == m for m in terms) % 2 for s in masks]
        for b in masks:
            if b.bit_count() & 1:
                continue
            m = b.bit_count() // 2
            limit = min(m, d)
            coeff = [sum(comb(m - i, j - i) for j in range(i, limit + 1)) % 2
                     for i in range(limit + 1)]
            rhs = 0
            for s in subsets(b):
                if s.bit_count() <= 2*limit and not s.bit_count() & 1:
                    rhs ^= coeff[s.bit_count() // 2] & pf[s] & pf[b ^ s] & f[s]
            assert pf[b] * f[b] == rhs
            identities += 1
        moments = {s: sum(1 << i for i, m in enumerate(monomials) if s & m == m)
                   for s in feasible}
        for price in sorted({costs_by_set[s] for s in feasible}):
            near = {}
            far = {}
            for s in feasible:
                if costs_by_set[s] <= price:
                    rank_insert(far, moments[s])
                    if (s ^ base).bit_count() <= 2*d:
                        rank_insert(near, moments[s])
            assert len(near) == len(far)
            thresholds += 1
    for n in range(4, 15, 2):
        edges = [(i, i + 1) for i in range(n - 1)]
        p = pfaffians(make_rows(n, edges))
        q = pfaffians(make_rows(n, edges[1:] + [(0, n - 1)]))
        assert [s for s in range(1, 1 << n, 2) if p[s] and q[s]] == [(1 << n) - 1]
    print(f"{identities} Pfaffian identities, {thresholds} threshold moment spaces, "
          f"{faces} optimal faces, {pattern_checks} label patterns, "
          f"{quotient_checks} forbidden-set quotients, 6 rank-two path pairs.")


if __name__ == "__main__":
    main()
