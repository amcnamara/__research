"""Exact checks for the old-clause representative bound on the complete numbered reader."""

from collections import Counter
from fractions import Fraction
from itertools import product


def differing_pairs(tiles):
    return sum(a != b for a, b in product(tiles, repeat=2))


def audit_five_ports():
    checked = 0
    for away in range(6):
        # Zero is the selected site's tile. An away record may still land there.
        worst = 0
        for arbitrary_tiles in product(range(away + 1), repeat=away):
            tiles = (0,) * (5 - away) + arbitrary_tiles
            worst = max(worst, differing_pairs(tiles))
            checked += 1
        assert worst == 9 * away - away**2 <= 8 * away
    return checked


def disjoint_triangles(size, active):
    """Four local proper signed clauses plus a fifth that may cross triangles."""
    assert 2 < active <= size
    records = []
    for i in range(size):
        for signs in range(5):
            b, c = i, i
            if i < active and signs == 4:
                b, c = (i + 1) % active, (i + 2) % active
            sites = (i, size + b, 2 * size + c)
            # Each signed row has a positive literal, so all ones is a witness.
            literals = tuple(-(v + 1) if signs & (1 << k) else v + 1 for k, v in enumerate(sites))
            records.append(literals)
    assert len(set(records)) == len(records) and all(max(row) > 0 for row in records)
    incident_tiles = [[] for _ in range(3 * size)]
    for row in records:
        sites = [abs(lit) - 1 for lit in row]
        home = min(sites) % size
        for site in sites:
            incident_tiles[site].append(home)
    assert all(len(tiles) == 5 for tiles in incident_tiles)
    counts = Counter()
    for tiles in incident_tiles:
        for left, right in product(tiles, repeat=2):
            counts[left != right] += 1
    total = counts.total()
    theta = Fraction(active, len(records))
    mismatch = Fraction(counts[True], total)
    assert mismatch == Fraction(16, 15) * theta
    return total, mismatch


def joint_price(scaled_density):
    error = Fraction(1, 2**25)
    distortion = (1 + error)**2 / ((1 - error) * (1 - 2 * error))
    deficit = Fraction(1, 1024) + distortion * Fraction(16, 15) * scaled_density
    cut = 4 * deficit / (1 + 3 * deficit)
    xi = Fraction(1, 10**6)
    return Fraction(2475, 137) * (cut + (1 + xi) * Fraction(1, 2**49)) / (1 - xi)


if __name__ == "__main__":
    local_cases = audit_five_ports()
    ordered_pairs = 0
    for size, active in ((5, 3), (17, 9), (101, 5), (101, 101)):
        total, _ = disjoint_triangles(size, active)
        ordered_pairs += total
    two = joint_price(Fraction(1, 25))
    one = joint_price(Fraction(3, 32)) / 2
    assert two < Fraction(279, 100) < Fraction(45, 16)
    assert one < Fraction(2801, 1000) < Fraction(45, 16)
    print(f"{local_cases} local tile choices and {ordered_pairs} ordered pairs checked")
    print(f"limiting joint price {float(two):.9f}, limiting cheaper price {float(one):.9f}")
