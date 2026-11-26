"""Three complement pairs subject to a global parity, over the 256-element field."""
from itertools import combinations, permutations, product


def multiply(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a = (a << 1) ^ (0x11B if a & 128 else 0)
        b >>= 1
    return result


def power(a, n):
    result = 1
    while n:
        if n & 1:
            result = multiply(result, a)
        a = multiply(a, a)
        n >>= 1
    return result


def dot(row, mask):
    return (row[0] if mask & 1 else 0) ^ (row[1] if mask & 2 else 0)


def pair_weights(rows, charts):
    weights = []
    for i in range(0, 6, 2):
        weights.append(tuple(
            multiply(dot(rows[i], charts[i][x]), dot(rows[i + 1], charts[i + 1][1 - x]))
            for x in (0, 1)))
    return weights


def contraction(weights, parity):
    even, odd = 1, 0
    for w0, w1 in weights:
        even, odd = multiply(even, w0) ^ multiply(odd, w1), multiply(odd, w0) ^ multiply(even, w1)
    return odd if parity else even


def direct_contraction(rows, charts, parity):
    total = 0
    for x in product((0, 1), repeat=3):
        if sum(x) % 2 != parity:
            continue
        word = [value for bit in x for value in (bit, 1 - bit)]
        weight = 1
        for row, chart, bit in zip(rows, charts, word):
            weight = multiply(weight, dot(row, chart[bit]))
        total ^= weight
    return total


def check_small_conditional_means():
    # Every pair of distinct nonzero parity normals on four bits, with all targets.
    words = list(product((0, 1), repeat=4))
    normalized = [(1 ^ one, one) for one in (2, 4, 6, 8)]
    checked = 0
    cancelled = 0
    for first, second in combinations(range(1, 16), 2):
        for a, b in product((0, 1), repeat=2):
            solutions = [
                word for word in words
                if sum(word[i] for i in range(4) if first & (1 << i)) % 2 == a
                and sum(word[i] for i in range(4) if second & (1 << i)) % 2 == b
            ]
            assert solutions
            found = False
            for size in range(3):
                for sites in combinations(range(4), size):
                    means = {}
                    for word in solutions:
                        weight = 1
                        for i, bit in enumerate(word):
                            if i not in sites:
                                weight = multiply(weight, normalized[i][bit])
                        key = tuple(word[i] for i in sites)
                        means[key] = means.get(key, 0) ^ weight
                    if any(means.values()):
                        found = True
                        break
                if found:
                    break
                if size == 0:
                    cancelled += 1
            assert found
            checked += 1
    return checked, cancelled


def slice_example():
    # Normalized one-bit means satisfy 2 + 4 + 6 = 0 in characteristic two.
    rows = []
    for mean in (2, 4, 6):
        activity = multiply(mean, power(1 ^ mean, 254))
        rows.extend([(1, activity), (1, 1)])
    charts = [(1, 2)] * 6
    weights = pair_weights(rows, charts)
    assert all(w0 and w1 and w0 != w1 for w0, w1 in weights)
    assert contraction(weights, 1) == direct_contraction(rows, charts, 1) == 0
    rows[0] = (1, 0)
    assert contraction(pair_weights(rows, charts), 1) == direct_contraction(rows, charts, 1) != 0


def check_simplex_cores():
    checked = 0
    for rank in range(2, 5):
        sites = list(range(1, 1 << rank))
        free = [site for site in sites if site & (site - 1)]
        normals = [0] * (1 << rank)
        for bit, site in enumerate(free):
            normals[site] = 1 << bit
            for j in range(rank):
                if site & (1 << j):
                    normals[1 << j] |= 1 << bit
        for z in range(4):
            for x in range(1 << len(free)):
                passed = True
                for site in sites:
                    active = (site & z).bit_count() % 2
                    target = (1 ^ (z >> 1)) if site == 1 else int(site == 2)
                    if active and (normals[site] & x).bit_count() % 2 != target:
                        passed = False
                        break
                assert passed == (z == 0)
                checked += 1
    return checked


def interpolated_rows():
    nodes = [[(1, 2)] * 6]
    for i, row in product(range(6), ((1, 0), (0, 1), (1, 1))):
        edit = nodes[0].copy()
        edit[i] = row
        nodes.append(edit)
    inverse = [0] + [power(a, 254) for a in range(1, 256)]
    denominator = []
    for i in range(len(nodes)):
        value = 1
        for j in range(len(nodes)):
            if i != j:
                value = multiply(value, i ^ j)
        denominator.append(inverse[value])

    for t in range(256):
        if t < len(nodes):
            yield nodes[t]
            continue
        value = 1
        for i in range(len(nodes)):
            value = multiply(value, t ^ i)
        basis = [multiply(value, multiply(denominator[i], inverse[t ^ i])) for i in range(len(nodes))]
        rows = []
        for i in range(6):
            a, b = nodes[0][i]
            offset = 1 + i * 3
            for j in range(offset, offset + 3):
                a ^= multiply(basis[j], nodes[j][i][0] ^ 1)
                b ^= multiply(basis[j], nodes[j][i][1] ^ 2)
            rows.append((a, b))
        yield rows


def main():
    slice_example()
    cube_checks, cube_cancellations = check_small_conditional_means()
    simplex_checks = check_simplex_cores()
    curve = list(interpolated_rows())
    charts = list(permutations((1, 2, 3), 2))
    checked = 0
    for left, right in product(range(6), repeat=2):
        encoding = [charts[(left + i * right) % 6] for i in range(6)]
        for parity in (0, 1):
            # Find a field point with nonzero block masses and nonzero word weights.
            for rows in curve:
                weights = pair_weights(rows, encoding)
                if all(w0 and w1 and w0 != w1 for w0, w1 in weights):
                    break
            else:
                # The proof only requires joint nonvanishing over F(t); the field
                # used here is large enough for the tested instances as well.
                raise AssertionError("no generic baseline among the samples")
            value = contraction(weights, parity)
            assert value == direct_contraction(rows, encoding, parity)
            if value == 0:
                for row in ((1, 0), (0, 1), (1, 1)):
                    changed = rows.copy()
                    changed[0] = row
                    changed_value = contraction(pair_weights(changed, encoding), parity)
                    assert changed_value == direct_contraction(changed, encoding, parity)
                    if changed_value:
                        break
                else:
                    raise AssertionError("one-site pin failed to expose the parity")
            checked += 1
    print(f"conditional parity cancellation and {checked} chart/target curve checks passed")
    print(f"{cube_checks} two-check cube tests passed, including {cube_cancellations} unedited cancellations")
    print(f"{simplex_checks} assignments checked across three tight projective-geometry cores")


if __name__ == "__main__":
    main()
