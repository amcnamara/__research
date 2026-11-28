"""Exact controls for a two-sector signed NAE spectral certificate."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from random import Random

from thermal_cuts_on_regular_graphs_of_growing_girth import literal_graph


def scaffold(scopes, word, types):
    rows = []
    for scope in scopes:
        for mask in types:
            row = tuple((-1 if (word >> v ^ mask >> j) & 1 else 1) * (v + 1)
                        for j, v in enumerate(scope))
            rows.append(row if len(rows) % 3 else tuple(-lit for lit in row))
    return rows


def loss(word, clauses):
    return sum(len({(word >> (abs(lit) - 1) & 1) ^ (lit < 0) for lit in row}) == 1
               for row in clauses)


def semidefinite(matrix):
    # Symmetric rational elimination handles the zero eigenvalues at the margin.
    a = [list(map(Q, row)) for row in matrix]
    while a:
        if a[0][0] < 0 or a[0][0] == 0 and any(a[0]):
            return False
        pivot = a[0][0]
        a = [[a[i][j] - (a[i][0] * a[0][j] / pivot if pivot else 0)
              for j in range(1, len(a))] for i in range(1, len(a))]
    return True


def native_certificate(n, clauses, w, gap):
    pairs = Counter()
    for row in clauses:
        for x, y in combinations(row, 2):
            key = tuple(sorted((abs(x) - 1, abs(y) - 1)))
            pairs[key] += 1 if (x > 0) == (y > 0) else -1
    lap = [[0] * n for _ in range(n)]
    for (i, j), weight in pairs.items():
        conductance = -weight * (-1)**((w >> i ^ w >> j) & 1)
        lap[i][i] += conductance
        lap[j][j] += conductance
        lap[i][j] -= conductance
        lap[j][i] -= conductance

    def at_margin(a):
        return [[lap[i][j] - a * ((i == j) - Q(1, n)) for j in range(n)] for i in range(n)]

    assert all(sum(row) == 0 for row in lap)
    assert semidefinite(at_margin(gap)) and not semidefinite(at_margin(gap + Q(1, 100)))
    losses = [loss(x, clauses) for x in range(1 << n)]
    assert min(losses) == losses[w]
    for x, failures in enumerate(losses):
        energy = sum(val * (-1)**((x >> i ^ x >> j) & 1) for (i, j), val in pairs.items())
        assert energy == 4 * failures - len(clauses)
        flipped = x ^ w
        boundary = sum(-lap[i][j] for i, j in pairs if (flipped >> i ^ flipped >> j) & 1)
        assert boundary == 2 * (failures - losses[w])
        h = min(flipped.bit_count(), n - flipped.bit_count())
        assert 4 * (failures - losses[w]) >= gap * h
    if gap:
        assert losses.count(min(losses)) == 2
    return losses, lap


def physical_graph(clauses, strength, copies):
    # On each base edge put the complete bipartite batch K_{K,K}, T=K.
    # Its action on centered cloud vectors is identically zero.
    ports, base = literal_graph(clauses, strength)
    edges = Counter(tuple(sorted((copies*u + i, copies*v + j))) for u, v in base
                    for i in range(copies) for j in range(copies))
    fibers = []
    opposite = 0
    for var in sorted(ports):
        fiber = 0
        for pos, neg in ports[var]:
            for j in range(copies):
                fiber |= 1 << (copies*pos + j) | 1 << (copies*neg + j)
                opposite |= 1 << (copies*neg + j)
        fibers.append(fiber)
    degree = Counter()
    for (i, j), multiplicity in edges.items():
        degree[i] += multiplicity
        degree[j] += multiplicity
    assert set(degree.values()) == {(strength + 2) * copies}
    return edges, fibers, opposite


def components(mask, neighbors):
    while mask:
        active = mask & -mask
        reached = 0
        while active:
            root = active & -active
            active ^= root
            reached |= root
            active |= neighbors[root.bit_length() - 1] & mask & ~reached
        yield reached
        mask ^= reached


def physical_checks(rows, w, gap, strength, copies, exhaustive, rng):
    edges, fibers, opposite = physical_graph(rows, strength, copies)
    n = sum(f.bit_count() for f in fibers)
    if copies > 1:
        assert max(edges.values()) == 1
    all_bits = (1 << n) - 1
    t = opposite
    for i, fiber in enumerate(fibers):
        if w >> i & 1:
            t ^= fiber
    losses = [loss(x, rows) for x in range(1 << len(fibers))]
    tk = copies**2
    d0 = max(f.bit_count() for f in fibers) // (2 * copies)
    b = copies * (Q(strength, 2) - 2)
    c = min(b, Q(copies * gap, 2 * d0))
    assert b > 0 and c > 0
    per_site = [Counter() for _ in range(n)]
    neighbors = [0] * n
    margins = [0] * n
    root_cut = 0
    for (u, v), value in edges.items():
        cut = (t >> u ^ t >> v) & 1
        root_cut += cut * value
        signed = value if cut else -value
        for i, j in ((u, v), (v, u)):
            per_site[i][signed] |= 1 << j
            neighbors[i] |= 1 << j
            margins[i] += signed
    assert root_cut == tk * ((3 * strength + 4) * len(rows) - 4 * losses[w])

    if exhaustive:
        masks = range(1 << n)
        energies = [0] * (1 << n)
    else:
        masks = {0, all_bits, t, t ^ all_bits}
        for x in range(1 << len(fibers)):
            masks.add(sum(fiber for i, fiber in enumerate(fibers) if x >> i & 1))
        for fiber in fibers:
            sites = [i for i in range(n) if fiber >> i & 1]
            masks.update(sum(1 << i for i in rng.sample(sites, size))
                         for size in range(len(sites) + 1))
        masks.update(rng.getrandbits(n) for _ in range(1000))
    checked_components = 0
    kept_mass = full_mass = 0

    def direct(mask):
        return sum(value * (1 if (t >> u ^ t >> v) & 1 else -1) for (u, v), value in edges.items()
                   if (mask >> u ^ mask >> v) & 1)

    for mask in masks:
        if exhaustive and mask:
            root = mask & -mask
            site = root.bit_length() - 1
            rest = mask ^ root
            energies[mask] = (energies[rest] + margins[site]
                              - 2 * sum(s * (m & rest).bit_count() for s, m in per_site[site].items()))
        delta = energies[mask] if exhaustive else direct(mask)
        h = majority = 0
        for i, fiber in enumerate(fibers):
            d = (mask & fiber).bit_count()
            size = fiber.bit_count()
            h += min(d, size - d)
            # Resolve a tie to physical positive-rail bit zero.
            bit = (w >> i & 1) ^ (2*d > size)
            if 2*d == size:
                bit = 0
            majority |= bit << i
        native_delta = losses[majority] - losses[w]
        assert (delta - 4 * tk * native_delta) * b.denominator >= b.numerator * h
        distance = min(mask.bit_count(), n - mask.bit_count())
        assert (delta * c.denominator >= c.numerator * distance
                and (delta == 0) == (distance == 0))
        if not exhaustive or mask % 251 == 0:
            x = t ^ mask
            actual = sum(value for (u, v), value in edges.items() if (x >> u ^ x >> v) & 1)
            assert actual + delta == root_cut
            sector = mask if mask.bit_count() == distance else all_bits ^ mask
            pieces = list(components(sector, neighbors))
            deficits = [direct(piece) for piece in pieces]
            assert all(d * c.denominator >= c.numerator * piece.bit_count()
                       for d, piece in zip(deficits, pieces))
            factors = [Q(1, 1 << d) for d in deficits]
            product = Q(1)
            for factor in factors:
                product *= factor
            assert product == Q(1, 1 << delta)
            checked_components += len(pieces)
        if exhaustive:
            mass = 1 << (root_cut - delta)
            full_mass += mass
            if 2 * mask.bit_count() < n or (2 * mask.bit_count() == n and not mask & 1):
                kept_mass += mass
    if exhaustive:
        assert full_mass == 2 * kept_mass
    return n, len(masks), checked_components


def main():
    rng = Random(791349)
    total_native = 0
    for n in range(3, 8):
        scopes = list(combinations(range(n), 3))
        w = rng.randrange(1 << n)
        structured = scaffold(scopes, w, (1, 2, 4))
        neutral = scaffold(scopes, w, (0, 1, 2, 4))
        for clauses, gap, expected in [(structured, n*(n-2), 0), (neutral, 0, len(scopes)),
                                       (structured + neutral, n*(n-2), len(scopes))]:
            losses, _ = native_certificate(n, clauses, w, gap)
            assert min(losses) == expected
            total_native += len(losses)

    w = 5
    three = scaffold([(0, 1, 2)], w, (1, 2, 4))
    # This optimum has one frustrated neutral block, and a negative net
    # conductance on pair 0,1. The other two conductances are +3.
    signed = three + scaffold([(0, 1, 2)], w, (4, 4, 0, 1, 2, 4))
    losses, lap = native_certificate(3, signed, w, 1)
    total_native += len(losses)
    assert losses[w] == 1 and sorted(-lap[i][j] for i, j in combinations(range(3), 2)) == [-1, 3, 3]
    base = physical_checks(three, w, 3, 6, 1, True, rng)
    lifted = physical_checks(signed, w, 1, 9, 2, False, rng)
    print(f"Native words={total_native}; signed frustrated gap=1, optimum=1")
    print(f"Regular base sites, exhaustive words, connected factors={base}")
    print(f"Simple two-clone lift sites, tested words, connected factors={lifted}")


if __name__ == "__main__":
    main()
