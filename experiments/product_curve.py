"""Two hidden affine blocks for which every one-site test misses the product."""
from itertools import product


def mul(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a = ((a << 1) ^ (0b1000011 if a & 32 else 0))
        b >>= 1
    return value


def power(a, exponent):
    value = 1
    while exponent:
        if exponent & 1:
            value = mul(value, a)
        a = mul(a, a)
        exponent >>= 1
    return value


def evaluate(rows):
    # Each pair permits exactly 01 or 10 in its own local column basis.
    result = 1
    for left, right in ((0, 1), (2, 3)):
        result = mul(result, mul(rows[left][0], rows[right][1]) ^ mul(rows[left][1], rows[right][0]))
    return result


def main():
    assert all(mul(a, power(a, 62)) == 1 for a in range(1, 64))
    baseline = [(1, 2)] * 4
    probes = [baseline]
    for i, vector in product(range(4), ((1, 0), (0, 1), (1, 1))):
        rows = baseline.copy()
        rows[i] = vector
        probes.append(rows)
    assert all(evaluate(probe) == 0 for probe in probes)

    denominators = []
    for i in range(len(probes)):
        denominator = 1
        for j in range(len(probes)):
            if i != j:
                denominator = mul(denominator, i ^ j)
        denominators.append(power(denominator, 62))
    hits = []
    for point in range(64):
        rows = [[0, 0] for _ in range(4)]
        for i, probe in enumerate(probes):
            coefficient = denominators[i]
            for j in range(len(probes)):
                if i != j:
                    coefficient = mul(coefficient, point ^ j)
            for site, vector in enumerate(probe):
                for component, value in enumerate(vector):
                    rows[site][component] ^= mul(coefficient, value)
        if point < len(probes):
            assert list(map(tuple, rows)) == probes[point]
        if evaluate(rows):
            hits.append(point)
    assert len(hits) >= 64 - 4 * (len(probes) - 1)
    print(f"all {len(probes)} listed tests miss; the interpolated curve hits at {len(hits)} of 64 points")


if __name__ == "__main__":
    main()
