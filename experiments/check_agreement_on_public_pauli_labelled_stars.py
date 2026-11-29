"""Replay literal Pauli histograms and the one- and many-copy fixed-device operators."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from agreement_on_public_pauli_labelled_stars import (
    count_transition, local_matrices, mixed_pair_success, repeated_agreement_matrix,
    same_pair_success, three_copy_enclosure, uniform_axis_mass,
)
from check_a_public_pauli_table_on_the_full_folded_sat_gap import actual_atoms
from check_unconditioned_three_occurrence_native_sources import transformed
from public_pauli_labels_on_folded_sat_stars import IndexedPauliLift, native_pauli_extension


def genuine_indexed_star(width):
    faces = {sign: [] for sign in (0, 1)}
    for _, old_pivot, sign, left, right, phase, _ in actual_atoms():
        if old_pivot == 0:
            faces[sign].append((left, (-1)**phase * right))
    rows = []
    for slot in range(30):
        sign = int(slot >= 15)
        left, right = faces[sign][slot % len(faces[sign])]
        def indexed(literal, index):
            return (1 if literal > 0 else -1) * (2 + 60 * abs(literal) + index)
        rows.append(((-1)**sign, indexed(left, 2 * slot), indexed(right, 2 * slot + 1)))
    return IndexedPauliLift(rows, width)


def printed_histograms():
    tested = Counter()
    for width in (1, 2, 12, 35):
        lift = genuine_indexed_star(width)
        radix = lift.radix
        addresses = (pivot + radix * row * ((radix**30 - 1) // (radix - 1))
                     for pivot, row in product(range(radix), repeat=2)) if width <= 2 else (
            0, lift.repeats // 7, lift.repeats - 1)
        histograms = {p: Counter() for p in ("ordinary", "bare", "decorated")}
        for address in addresses:
            rows = lift.star(0, address)
            source = {abs(v): lift.named_site(abs(v))[1] for row in rows for v in row}
            for p in histograms:
                if width == 2 and p != "ordinary":
                    continue
                if p == "ordinary":
                    printed, table = rows, source
                else:
                    printed, table, _ = native_pauli_extension(rows, source, width, p == "decorated")
                occurrence = Counter(table[abs(v)][0] for row in printed for v in row)
                if p != "ordinary":
                    counts = (23,14,6,14) if p == "bare" else (29,20,6,20)
                    expected = Counter()
                    for row in rows:
                        expected[0] += counts[0]
                        for literal, count in zip(row, counts[1:]):
                            expected[source[abs(literal)][0]] += count
                    assert occurrence == expected
                    # Shuffle the numbered rows, all within-row positions, gauges and names.
                    if width >= 12:
                        scrambled, gauge = transformed(printed, Random(100 + width))
                        image = {abs(gauge[v]): axis for v,(axis,_) in table.items()}
                        assert Counter(image[abs(v)] for row in scrambled for v in row) == expected
                        tested["scrambled occurrences"] += 3 * len(scrambled)
                tested[p + " occurrences"] += 3 * len(printed)
                histograms[p].update(occurrence)
        if width <= 2:
            dimension = 1 << width
            for p, histogram in histograms.items():
                if not histogram:
                    continue
                u = uniform_axis_mass(dimension, p)
                for axis in range(dimension**2):
                    probability = u / dimension**2 + (1 - u) * (axis == 0)
                    assert histogram[axis] == probability * histogram.total()
                    tested["weighted direction bins"] += 1
    return tested


def pauli_action(axis, word, width, transposed=False):
    d = 1 << width
    z, x = axis % d, axis // d
    y_count = (z & x).bit_count()
    exponent = y_count + 2 * (z & word).bit_count() + 2 * transposed * y_count
    return word ^ x, (1, 1j, -1, -1j)[exponent % 4]


def literal_twirl():
    entries = 0
    for width in (1, 2, 3):
        d = 1 << width
        for transpose, a, b in product((False, True), range(d), range(d)):
            column = Counter()
            for axis in range(d**2):
                left, lphase = pauli_action(axis, a, width)
                right, rphase = pauli_action(axis, b, width, transpose)
                column[left, right] += lphase * rphase
            for i, j in product(range(d), repeat=2):
                expected = int(a == b and i == j) if transpose else int((i, j) == (b, a))
                assert column[i, j] == d * expected
                entries += 1
    return entries


def repeated_checks():
    cases = 0
    for d in (2, 4, 8):
        for printer in ("ordinary", "bare", "decorated"):
            u = uniform_axis_mass(d, printer)
            matrices = local_matrices(d, u)
            assert same_pair_success(d, u) == sum(matrices[0][0])
            assert mixed_pair_success(d, u) == sum(sum(row[0] for row in m) for m in matrices)/3
            for t in range(1, 5):
                compressed = repeated_agreement_matrix(d, u, t)
                for source in product(range(2), repeat=t):
                    column = Counter()
                    for target in product(range(2), repeat=t):
                        entry = sum(prod(m[y][x] for x,y in zip(source,target)) for m in matrices)/F(3)
                        column[sum(target)] += entry
                        cases += 1
                    assert all(column[i] == compressed[i][sum(source)] for i in range(t + 1))
                for m in matrices:
                    assert sum(count_transition(m,t,0,i) for i in range(t+1)) == (m[0][0]+m[1][0])**t
    # Positive traces for the three possible mixed orientations. The trace form of
    # Holder bounds every pattern by the common-orientation pattern exactly.
    def pair_trace(matrices, word):
        a,b,c,d = 1,0,0,1
        for index in word:
            ((s,t),(v,w)) = matrices[index]
            a,b,c,d = a*s+b*v,a*t+b*w,c*s+d*v,c*t+d*w
        return a+d
    trace_tests = 0
    mats = local_matrices(2, uniform_axis_mass(2, "ordinary"))
    for power in range(1, 6):
        traces = {w:pair_trace(mats,w) for w in product(range(3), repeat=power)}
        aligned = sum(value**3 for value in traces.values())
        for choices in product(range(3),repeat=3):
            total = sum(prod(traces[tuple((j-shift)%3 for j in w)] for shift in choices)
                        for w in traces)
            assert total <= aligned
            trace_tests += 1
    return cases, trace_tests


def registered_enclosures():
    comparisons = 0
    results = []
    for q in (12,35):
        d = 1 << q
        for p, interval in (("ordinary",(416666,416667)),("bare",(563723,563724)),
                            ("decorated",(555528,555529))):
            u = uniform_axis_mass(d,p)
            low, high = three_copy_enclosure(d,u,100)
            assert F(interval[0],10**6) < low <= high < F(interval[1],10**6)
            assert 1 - mixed_pair_success(d,u) > F(1,6)
            assert same_pair_success(d,u)**3 < low
            comparisons += 3
            results.append((q,p,float(same_pair_success(d,u)**3),float(high)))
    return comparisons,results


if __name__ == "__main__":
    print("Literal address and occurrence checks", dict(printed_histograms()))
    print("Exact Gaussian-integer twirl entries", literal_twirl())
    print("Explicit repeated words and orientation trace powers", repeated_checks())
    print("Rational registered probability enclosures", registered_enclosures())
