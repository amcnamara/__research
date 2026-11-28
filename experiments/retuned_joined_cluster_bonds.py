"""Exact conditional bond odds in shell-isolated Margulis stars and pairs."""

from fractions import Fraction
from math import prod

from sampler_local_views import gate_weight, mgg_edges


def horizontal(v, side, offset, sign=1):
    x, y = divmod(v, side)
    return ((x + sign * (2*y + offset)) % side) * side + y


def regular_patches(side):
    edges = mgg_edges(side)
    adj = [[] for _ in range(side**2)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    adjacent = [set(row) for row in adj]
    count = 0
    witness = None
    for u, neighbors in enumerate(adjacent):
        v = horizontal(u, side, 0)
        if u % 64 == 0 or v % 64 == 0 or len(neighbors) != 8 or len(adjacent[v]) != 8:
            continue
        if neighbors & adjacent[v] or any(neighbors & adjacent[w] for w in neighbors):
            continue
        boundary = (neighbors | adjacent[v]) - {u, v}
        bypass = [(horizontal(u, side, 1, sign), horizontal(v, side, 1, sign))
                  for sign in (1, -1)]
        if len({w for pair in bypass for w in pair}) != 4:
            continue
        assert all(a in boundary and b in boundary and b in adjacent[a] for a, b in bypass)
        assert len(boundary) == 14
        count += 1
        if witness is None:
            vertices = [u, v, *sorted(boundary)]
            ids = {w: i for i, w in enumerate(vertices)}
            inside = [(ids[a], ids[b]) for a, b in edges if a in ids and b in ids]
            if len(inside) == 17:
                witness = inside
    return count, witness


def bond_histogram(n, edges):
    """Enumerate the bond coefficients with and without the local correction."""
    histogram = [0] * (len(edges) + 1)
    corrected = histogram.copy()

    def visit(i, opened, components):
        if i == len(edges):
            rank = n - len(components)
            weight = 1 << rank
            histogram[opened] += weight
            corrected[opened] += weight * (1 << (opened - rank))
            return
        visit(i + 1, opened, components)
        u, v = edges[i]
        left = next(block for block in components if block & (1 << u))
        right = next(block for block in components if block & (1 << v))
        if left != right:
            components = [block for block in components if block not in (left, right)] + [left | right]
        visit(i + 1, opened + 1, components)

    visit(0, 0, [1 << i for i in range(n)])
    return histogram, corrected


def factor(n, histogram, closed):
    e = len(histogram) - 1
    return sum(m * (1-closed)**j * closed**(e-j)
               for j, m in enumerate(histogram)) / 2**n


def check_pair(patch):
    flipped = [(a, b) for a, b in patch if (a < 2) == (b < 2)]
    assert len(patch) - len(flipped) == 14
    whole, corrected_whole = bond_histogram(16, patch)
    minority, corrected_minority = bond_histogram(16, flipped)
    star, _ = bond_histogram(9, [(0, i) for i in range(1, 9)])
    t = Fraction(1, 2**95)
    tested = 0
    for z in (t/2, t, 2*t, Fraction(1, 32), Fraction(1, 5), Fraction(4, 5), Fraction(1)):
        closed = 2*z / (1 + z)
        single_odds = closed**8 / (2**9 * factor(9, star, closed))
        pair_odds = closed**14 * factor(16, minority, closed) / factor(16, whole, closed)
        assert single_odds == z**8
        assert pair_odds >= z**14
        p = 1 - z
        assert pair_odds * (1 - p**4 - p**6 / 2 + 3*p**7 / 4) == z**14
        corrected_odds = closed**14 * factor(16, corrected_minority, closed) / factor(16, corrected_whole, closed)
        assert corrected_odds == z**14
        if z <= 2*t:
            assert pair_odds * (1 + Fraction(1, 2**24)) >= 4*z**14
        if 3*z**8 <= 2*t**8:
            assert single_odds / (1 + single_odds) <= Fraction(2, 3) * t**8
        else:
            assert pair_odds / (1 + pair_odds) >= Fraction(19, 10) * t**14
        tested += 1
    penalty = Fraction(1, 32)
    odds = 2 * penalty / (1 + penalty**2)
    weights = []
    for word in range(4):
        spins = [(word >> i) & 1 for i in range(16)]
        weights.append(prod(gate_weight(1, 1 - spins[a], spins[b], penalty) *
                            gate_weight(1, spins[a], 1 - spins[b], penalty) for a, b in patch))
    assert [w / weights[0] for w in weights] == [1, odds**8, odds**8, odds**14]
    return tested


def check_constants():
    assert Fraction(101, 100)**27 * Fraction(396, 379) < Fraction(7, 5)
    assert Fraction(101, 100)**51 * Fraction(396, 364) < Fraction(11, 6)
    assert (Fraction(80, 39) / (1 + Fraction(1, 2**24)))**4 * Fraction(2, 3)**7 > 1
    t = Fraction(1, 2**95)
    assert 1 / (Fraction(7, 5) + t**8) > Fraction(7, 10)
    assert Fraction(39, 20) / (1 + Fraction(39, 20)*t**14) > Fraction(19, 10)
    assert Fraction(7, 10) - Fraction(11, 16) == Fraction(1, 80)
    assert Fraction(11, 16) - Fraction(2, 3) >= Fraction(1, 80)
    assert Fraction(15, 8) - Fraction(11, 6) >= Fraction(1, 80)
    assert Fraction(19, 10) - Fraction(15, 8) >= Fraction(1, 80)
    penalty = Fraction(1, 2**96)
    assert penalty**2 / 2 >= Fraction(19, 10) * (2 * penalty)**14


if __name__ == "__main__":
    sizes = (16, 24, 32, 64, 128)
    counts = []
    selected = None
    for side in sizes:
        count, patch = regular_patches(side)
        counts.append(count)
        if selected is None and patch is not None:
            selected = patch
    assert selected is not None and counts[-1] > sizes[-1]**2 // 2
    print(f"Checked {sum(counts):,} two-square patches at sides {sizes}; counts {counts}.")
    print(f"Checked {check_pair(selected)} exact star and pair probability ratios and four padded-gate weights.")
    check_constants()
    print("Verified both physical comparison factors and every separation margin.")
