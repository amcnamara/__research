"""Finite checks of RC-PACK fusion, packing search, and pinned f-factors."""

from functools import cache
from itertools import combinations, product
from random import Random


def incidences(edges, n):
    masks = [0] * n
    for i, (u, v) in enumerate(edges):
        masks[u] |= 1 << i
        masks[v] |= 1 << i
    return masks


def factors(edges, demands):
    masks = incidences(edges, len(demands))
    return [
        word for word in range(1 << len(edges))
        if all((word & mask).bit_count() == f for mask, f in zip(masks, demands))
    ]


def has_perfect_matching(adj):
    @cache
    def match(free):
        if not free:
            return True
        bit = free & -free
        options = adj[bit.bit_length() - 1] & (free ^ bit)
        while options:
            mate = options & -options
            if match(free ^ bit ^ mate):
                return True
            options ^= mate
        return False

    return len(adj) % 2 == 0 and match((1 << len(adj)) - 1)


def factor_gadget(edges, demands, pins, values):
    demand = list(demands)
    residual = []
    for i, (u, v) in enumerate(edges):
        if (pins >> i) & 1:
            used = (values >> i) & 1
            demand[u] -= used
            demand[v] -= used
        else:
            residual.append((u, v))
    ports = [[] for _ in demands]
    adj = [0] * (2 * len(residual))

    def join(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    for i, (u, v) in enumerate(residual):
        ports[u].append(2 * i)
        ports[v].append(2 * i + 1)
        join(2 * i, 2 * i + 1)
    for local, f in zip(ports, demand):
        if not 0 <= f <= len(local):
            return False
        for _ in range(len(local) - f):
            dummy = len(adj)
            adj.append(0)
            for p in local:
                join(dummy, p)
    return has_perfect_matching(adj)


def test_pinned_factors(rng):
    checked = feasible = 0
    for n in range(3, 7):
        all_edges = list(combinations(range(n), 2))
        for _ in range(60):
            edges = rng.sample(all_edges, rng.randrange(1, min(10, len(all_edges)) + 1))
            masks = incidences(edges, n)
            witness = rng.randrange(1 << len(edges))
            demands = [(mask & witness).bit_count() for mask in masks]
            for _ in range(4):
                pins = rng.randrange(1 << len(edges))
                values = rng.choice([witness, rng.randrange(1 << len(edges))])
                expected = any((x ^ values) & pins == 0 for x in factors(edges, demands))
                assert factor_gadget(edges, demands, pins, values) == expected
                checked += 1
                feasible += expected
    assert 0 < feasible < checked
    return checked, feasible


def test_fibers():
    graphs = [
        (list(combinations(range(4), 2)), [1] * 4),
        (list(combinations(range(4), 2)), [2] * 4),
        ([(u, v) for u in range(3) for v in range(3, 6)], [1] * 6),
        ([(u, v) for u in range(4) for v in range(4, 6)], [1] * 4 + [2, 2]),
    ]
    tested = separated = extras = 0
    for edges, demands in graphs:
        n = len(edges)
        masks = incidences(edges, len(demands))
        checks = [masks[u] for u, _ in edges]
        original = factors(edges, demands)
        for t in [2, 3]:
            for seeds in combinations(original, t):
                varying = 0
                for w in seeds:
                    varying |= w ^ seeds[0]
                for body in range(1, 1 << n):
                    if body & ~varying:
                        continue
                    if any((body >> i) & 1 and (checks[i] & body) != 1 << i
                           for i in range(n)):
                        continue
                    groups = {}
                    fixed_ones = 0
                    for i in range(n):
                        if body >> i & 1:
                            continue
                        profile = tuple(w >> i & 1 for w in seeds)
                        if all(profile):
                            fixed_ones |= 1 << i
                        elif any(profile):
                            groups[profile] = groups.get(profile, 0) | (1 << i)
                    groups = list(groups.values())
                    assert len(groups) <= (1 << t) - 2
                    retained = set()
                    body_bits = [1 << i for i in range(n) if body >> i & 1]
                    for selection in range(1 << len(groups)):
                        outside = fixed_ones
                        for j, block in enumerate(groups):
                            if selection >> j & 1:
                                outside |= block
                        rows = []
                        for choices in product(range(2), repeat=len(body_bits)):
                            word = outside | sum(b * bit for bit, b in zip(body_bits, choices))
                            if all((word & mask).bit_count() == f
                                   for mask, f in zip(masks, demands)):
                                rows.append(word)
                        assert len(rows) <= 1
                        retained.update(rows)
                    assert set(seeds) <= retained <= set(original)
                    extras += len(retained) > t
                    separated += len({w & body for w in seeds}) == t
                    tested += 1
    assert extras and separated
    return tested, separated, extras


def find_far_by_pins(words, n, centers, radius):
    options = list(combinations(range(n), radius + 1))
    for selections in product(options, repeat=len(centers)):
        mask = values = 0
        for center, sites in zip(centers, selections):
            chosen = sum(1 << i for i in sites)
            target = chosen & ~center
            if mask & chosen & (target ^ values):
                break
            mask |= chosen
            values |= target
        else:
            for w in words:
                if w & mask == values:
                    return w
    return None


def test_search(rng):
    tested = 0
    for n in range(2, 8):
        for _ in range(18):
            words = sorted(set(rng.choices(range(1 << n), k=12)))
            radius = rng.randrange(3)
            centers = []
            for _ in range(3):
                candidate = find_far_by_pins(words, n, centers, radius)
                possible = [w for w in words if all((c ^ w).bit_count() > radius
                                                      for c in centers)]
                assert candidate in possible if possible else candidate is None
                tested += 1
                if candidate is None:
                    break
                centers.append(candidate)
    return tested


if __name__ == "__main__":
    rng = Random(31768)
    pinned, feasible = test_pinned_factors(rng)
    fibers, separated, extras = test_fibers()
    print(f"{pinned} pinned factor gadgets ({feasible} feasible)")
    print(f"{fibers} fusion minors ({separated} separated on body, {extras} with extra rows)")
    print(f"{test_search(rng)} discrepancy searches")
