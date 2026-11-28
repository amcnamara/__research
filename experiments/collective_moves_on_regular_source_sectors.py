"""Finite controls for phase interpolation and a native collective-move barrier."""

from fractions import Fraction
from itertools import combinations
from math import comb, fsum, log, log1p


def edge_parity(word, u, v):
    return ((word >> u) ^ (word >> v)) & 1


def cut(word, edges):
    return sum(w * edge_parity(word, u, v) for u, v, w in edges)


def good_defects(defects):
    for i in range(3):
        part = (defects >> (4 * i)) & 15
        if part.bit_count() > 2 or (part.bit_count() == 2 and part & 1):
            return False
    return True


def majority(word):
    result = 0
    for i in range(3):
        # The high two bits are the negative rail.
        part = ((word >> (4 * i)) & 15) ^ 12
        if part.bit_count() > 2 or (part.bit_count() == 2 and part & 1):
            result |= 1 << i
    return result


def sync(phase):
    return sum((3 if (phase >> i) & 1 else 12) << (4 * i) for i in range(3))


def interpolation_control():
    # One native row (+,-,+), two clones per literal rail, complete batches.
    # The consistency weight is a parallel multiplicity on this finite fixture.
    weight = 16
    degree = clones = 2
    consistency = [(4 * i + a, 4 * i + b, weight)
                   for i in range(3) for a in (0, 1) for b in (2, 3)]
    triangles = []
    for rails in ((0, 2, 0), (2, 0, 2)):
        for i, j in combinations(range(3), 2):
            for a in (0, 1):
                for b in (0, 1):
                    triangles.append((4 * i + rails[i] + a, 4 * j + rails[j] + b, 1))

    edges = consistency + triangles
    sectors = [0] * 8
    for word in range(1 << 12):
        sectors[majority(word)] += 1 << cut(word, edges)
    defects = [x for x in range(1 << 12) if good_defects(x)]
    assert len(defects) == 512
    base = [sync(s) for s in range(8)]
    raw = [int((s ^ 2) in (0, 7)) for s in range(8)]
    coefficients = [[1 - 2 * edge_parity(t, u, v) for u, v, _ in triangles] for t in base]
    penalties = [cut(x, consistency) for x in defects]
    walls = [[i for i, (u, v, _) in enumerate(triangles) if edge_parity(x, u, v)]
             for x in defects]
    energies = [[sum(a[i] for i in wall) - b for wall, b in zip(walls, penalties)]
                for a in coefficients]
    normalized = []
    for s, t in enumerate(base):
        assert cut(t, edges) == (3 * weight + 4 - 4 * raw[s]) * degree * clones
        assert all(majority(t ^ d) == s for d in defects)
        value = sum(Fraction(2) ** e for e in energies[s])
        assert value == Fraction(sectors[s], 1 << cut(t, edges))
        normalized.append(value)

    # delta=0 on the centered cloud spaces. The one-sided spectral bound is zero.
    cost = degree * (weight // 2 - 2)
    eta = 1 / (2**cost - (weight * degree)**2)
    largest_correction = largest_defect = 0.0
    for s, t in combinations(range(8), 2):
        flipped = sum(a != b for a, b in zip(coefficients[s], coefficients[t]))
        assert flipped == (0 if (s ^ t) == 7 else 4 * degree * clones)
        left, right = energies[s], energies[t]
        slopes = [y - x for x, y in zip(left, right)]

        def log_partition(position):
            terms = (2.0 ** (a + position * b) for a, b in zip(left[1:], slopes[1:]))
            return log1p(fsum(terms)) / log(2)

        correction = log1p(float(normalized[t] / normalized[s] - 1)) / log(2)
        assert abs(correction - (log_partition(1) - log_partition(0))) < 1e-15
        assert abs(correction) <= 4 * eta * flipped
        largest_correction = max(largest_correction, abs(correction))
        for alpha in (0, 0.25, 0.5, 0.75, 1):
            weights = [2.0 ** (a + alpha * b) for a, b in zip(left, slopes)]
            z = fsum(weights)
            for v in range(12):
                probability = fsum(w for w, d in zip(weights, defects) if d & (1 << v)) / z
                assert probability <= eta
                largest_defect = max(largest_defect, probability)
            derivative = fsum(b * w for b, w in zip(slopes, weights)) / z
            assert abs(derivative) <= 4 * eta * flipped
            step = 1e-4
            difference = (log_partition(alpha + step) - log_partition(alpha - step)) / (2 * step)
            assert abs(derivative - difference) < 2e-12
    assert largest_correction > 1e-10
    print(f"4096 physical words, 8 exact sectors, 140 interpolation points, max defect {largest_defect:.3g}")
    print(f"largest nonzero log2 correction to synchronized odds {largest_correction:.3g}")


def source_control():
    # Each copy of H is K_{8,8}. Sets of size <=8 have edge expansion >=4.
    n = 16
    degree = 8
    h = 4
    pairs = []
    rows = []
    occurrences = [0] * (2 * n)

    def pair(u, v, equal, z):
        assert len({u, v, z}) == 3
        pairs.append((u, v, int(not equal)))
        rows.extend(((u, v, z, int(equal), neg_z) for neg_z in (0, 1)))
        for site in (u, v, z):
            occurrences[site] += 2

    for shore in (0, 1):
        for i in range(8):
            for j in range(8, 16):
                pair(shore * n + i, shore * n + j, True, (1 - shore) * n + i)
    for i in range(n):
        pair(i, n + i, False, (i + 1) % n)
    assert len(rows) == 2 * (degree + 1) * n and max(occurrences) <= 4 * (degree + 1)

    # Bit-parallel evaluation of the signed printed tests and of the pair energies.
    masks = [[0, 0, 0] for _ in range(2 * n)]
    flips_b = flips_c = 0
    for c, (a, b, d, nb, nc) in enumerate(rows):
        for j, v in enumerate((a, b, d)):
            masks[v][j] |= 1 << c
        flips_b |= nb << c
        flips_c |= nc << c
    checks = (1 << len(rows)) - 1
    incident = [0] * (2 * n)
    wanted = 0
    for edge, (u, v, sign) in enumerate(pairs):
        incident[u] |= 1 << edge
        incident[v] |= 1 << edge
        wanted |= sign << edge

    def score(changed):
        a, b, c, boundary = 0, 0, 0, 0
        for site in changed:
            u, v, w = masks[site]
            a ^= u
            b ^= v
            c ^= w
            boundary ^= incident[site]
        raw = (checks ^ ((a ^ b ^ flips_b) | (a ^ c ^ flips_c))).bit_count()
        assert raw == (wanted ^ boundary).bit_count()
        crossing = ((a ^ b) | (a ^ c)).bit_count()
        assert crossing <= max(occurrences) * len(changed)
        return raw

    assert score([]) == n and score(range(n)) == score(range(n, 2 * n)) == 0
    radius, move = n // 4, n // 8
    basin_weight = shell_weight = 0.0
    cases = 0
    for j in range(radius + 1):
        for changed in combinations(range(2 * n), j):
            rise = score(changed) - n
            assert rise >= (h - 1) * j
            # Illustrate the shell estimate on the exactly synchronized phase score,
            # for the finite fixture only. The physical interpolation is checked above.
            rel = 2.0 ** (-4 * rise)
            basin_weight += rel
            if j > radius - move:
                shell_weight += rel
            cases += 1
    shell_bound = sum(comb(2 * n, j) * 2.0 ** (-4 * (h - 1) * j)
                      for j in range(radius - move + 1, radius + 1))
    assert 0 < shell_weight / basin_weight < shell_bound < 1e-6
    print(f"{len(rows)} proper signed rows, actual maximum occurrence {max(occurrences)}")
    print(f"{cases} basin words, radius {radius}, allowed majority flips {move}, ideal shell mass {shell_weight / basin_weight:.3g}")


if __name__ == "__main__":
    interpolation_control()
    source_control()
