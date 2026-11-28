"""Exact finite controls for the buffered nonneighbor test on joined expanders."""

from fractions import Fraction
from itertools import product

from interior_selector_marginal import A, W, bridge, mul, power, private, trace_chain


def gate_checks():
    count = 0
    for k in (Fraction(1, 5), Fraction(2, 7), Fraction(5, 6)):
        for first, second, third, selector in product(range(2), repeat=4):
            tail = second or third
            mass = sum(k ** (int(gate != (selector and not first)) + int(gate and not tail))
                       for gate in range(2))
            predicted = 1 + k if tail else 1 + k * k
            if selector and not (first or tail):
                predicted *= 2 * k / (1 + k * k)
            assert predicted == mass
            count += 1
    return count


def buffer_checks():
    """Compare every entry before and after an exact rational rank-one replacement."""
    count = 0
    for spacer in (1, 2, 4):
        letters = [mul(private(c), bridge(spacer)) for c in (0, 1)]
        probes = [mul(private(c, probe=True), bridge(spacer, demand=1)) for c in (0, 1)]
        for length in (1, 2, 4, 8):
            run = power(letters[1], length)
            left = [run[i][0] for i in range(3)]
            right = [Fraction(val, run[0][0]) for val in run[0]]
            rank_one = [[a * b for b in right] for a in left]
            ratios = [rank_one[i][j] / run[i][j] for i, j in product(range(3), repeat=2)]
            lo, hi = min(ratios), max(ratios)
            assert hi / lo - 1 < Fraction(1, 500 ** length)
            activity = [sum(right[i] * mat[i][j] * left[j]
                            for i, j in product(range(3), repeat=2)) for mat in letters]
            rho = Fraction(W ** spacer + 2, W ** spacer - 1)
            ideal = Fraction(15 * A + 3, 15 * A + 5)
            assert ideal / rho**2 <= activity[0] / activity[1] <= ideal * rho**2
            for controls in product(range(2), repeat=3):
                for probe in probes:
                    original = [run]
                    scalar = trace_chain([rank_one, probe])
                    for control in controls:
                        original.extend((letters[control], run))
                        scalar *= activity[control]
                    exact = trace_chain(original + [probe])
                    assert lo**4 * exact <= scalar <= hi**4 * exact
                    count += 1
    return count


def bit(mask, index):
    return (mask >> index) & 1


def grow(seed, available, neighbors):
    component = seed
    while True:
        expanded = component
        for i, row in enumerate(neighbors):
            if bit(component, i):
                expanded |= row & available
        if expanded == component:
            return component
        component = expanded


def removal_checks():
    """Test every union of whole minority components on the eight-vertex cube."""
    edges = [(i, i ^ (1 << j)) for i in range(8) for j in range(3) if not bit(i, j)]
    signs = 0b10101001
    q, coupling = 5, 4

    def weight(zeros):
        walls = sum(bit(zeros, i) != bit(zeros, j) for i, j in edges)
        return q ** (coupling * (len(edges) - walls) + (zeros ^ signs).bit_count())

    count = 0
    for zeros in range(256):
        if zeros.bit_count() > 4:
            continue
        subset = zeros
        while subset:
            crosses = any((bit(subset, i) != bit(subset, j)) and
                          bit(zeros, i) and bit(zeros, j) for i, j in edges)
            if not crosses:
                # Every cube set of size at most four has at least its size in outgoing edges.
                assert weight(zeros) * q ** ((coupling - 1) * subset.bit_count()) <= weight(zeros ^ subset)
                count += 1
            subset = (subset - 1) & zeros
    return count


INTERIOR = 0b01111110
SEED = 0b00111100
PATH = [((1 << (i + 1)) | ((1 << i) >> 1)) & 255 for i in range(8)]


def patch_weight(zeros, pair, q):
    """Scalar printed factors on a path with two pins, two incident gates and rewards."""
    walls = sum(bit(zeros, i) != bit(zeros, i + 1) for i in range(7))
    weight = q ** (2 * (7 - walls))
    for i in range(1, 7):
        weight *= q + 1 if bit(zeros, i) else 2 * q
    for raw_index, pin, gate in ((0, 3, 2), (1, 4, 5)):
        x = bit(pair, raw_index)
        weight *= 1 if x and bit(zeros, pin) else q
        # Neighbor is one. These are the two private-gate sums times q squared each.
        if x:
            weight *= (q * q + q) * (q * q + 1)
        else:
            weight *= (q * q + 1 if bit(zeros, gate) else 2 * q) * (q * q + q)
    return weight


def replica_checks(q):
    """Exact swap with a nonferromagnetic exterior and a majority constraint.

    The two external path sites share an additional antiferromagnetic factor.
    A future raw bit changes their fields and pins some of twelve further exterior
    selectors. Check the law marginalizing that raw bit and both pinned prefixes.
    """
    wired = {mask: tuple(patch_weight(mask, pair, q) for pair in range(4))
             for mask in range(256) if mask & ~INTERIOR == 0}
    reference = [sum(row[pair] for row in wired.values()) for pair in range(4)]
    assert reference[0] * reference[3] > reference[1] * reference[2]
    reference_total = sum(reference)
    weighted = {}
    for future in range(2):
        for mask in range(256):
            left, right = bit(mask, 0), bit(mask, 7)
            fixed_zeros = 1 + 2 * future
            if mask.bit_count() + fixed_zeros >= 10:
                continue
            outer = (31 if left != right else 1) * (2 + future + 3 * left + 5 * right * future)
            weighted[future, mask] = tuple(outer * patch_weight(mask, pair, q) for pair in range(4))

    bad = [0, 0]
    good = [0, 0]
    physical = [[0] * 4 for _ in range(2)]
    swaps = 0
    for (future, first), row in weighted.items():
        for pair, entry in enumerate(row):
            physical[future][pair] += entry
        for second, other in wired.items():
            component = grow(SEED, SEED | first | second, PATH)
            outside_zeros = 1 + 2 * future + (first & ~INTERIOR).bit_count()
            mass = sum(row) * sum(other)
            if component & ~INTERIOR or outside_zeros + INTERIOR.bit_count() >= 10:
                bad[future] += mass
                continue
            good[future] += mass
            changes = (first ^ second) & component
            first_new, second_new = first ^ changes, second ^ changes
            assert grow(SEED, SEED | first_new | second_new, PATH) == component
            moved, moved_other = weighted[future, first_new], wired[second_new]
            for x, y in product(range(4), repeat=2):
                assert row[x] * other[y] == moved[y] * moved_other[x]
                swaps += 1

    for futures in ((0,), (1,), (0, 1)):
        marginal = [sum(physical[f][pair] for f in futures) for pair in range(4)]
        assert marginal[0] * marginal[3] > marginal[1] * marginal[2]
        total = sum(marginal) * reference_total
        assert sum(bad[f] + good[f] for f in futures) == total
        assert 0 < sum(bad[f] for f in futures) < total
        tv_numerator = sum(abs(marginal[i] * reference_total - reference[i] * sum(marginal))
                           for i in range(4))
        assert tv_numerator <= 2 * sum(bad[f] for f in futures)
    return swaps


if __name__ == "__main__":
    print(f"Verified {gate_checks()} padded gate sums and {buffer_checks()} buffered physical traces.")
    print(f"Checked {removal_checks()} minority-component deletions on the cube.")
    swaps = sum(replica_checks(q) for q in (3, 7, 12))
    print(f"Verified {swaps:,} replica exchanges and nine raw pair marginals with a free or pinned future bit.")
