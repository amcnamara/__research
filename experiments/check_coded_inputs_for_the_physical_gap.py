"""Check modular code distances, folded inventories, gap witnesses and actual numbered rows."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from arithmetic_routing_and_numbered_native_rows import IndexedNativePrint, compile_formula
from check_physical_energy_on_projected_xor_charges import literal_from_group
from check_sat_loss_at_five_row_junctions import print_native
from coded_inputs_for_the_physical_gap import (
    BalancedPacketPrint, connected_header, marker_alternatives, modular_code_forms,
    translated_pivot,
)
from signed_pair_summaries_on_affine_sat import clauses_for


def code_distances():
    results = []
    for p, n in product((2, 3, 5), (3, 5, 6)):
        forms = list(modular_code_forms(p, n))
        codes = []
        for word in product((0, 1), repeat=n):
            scalars = [sum(a * b for a, b in zip(form, word)) % p for form in forms]
            codes.append(sum(1 << (p * i + y) for i, y in enumerate(scalars)))
        length = p * len(forms)
        distances = [(x ^ y).bit_count() for x, y in combinations(codes, 2)]
        assert p * p * min(distances) >= (p - 1) * length
        results.append((p, n, length, min(distances), len(distances)))
    return results


def folded_packets():
    moves = 0
    for u in (1, 2, 3):
        domain = range(1 << (1 << u))
        baseline = Counter(translated_pivot(f, 0, u) for f in domain)
        for shift in range(1 << u):
            assert Counter(translated_pivot(f, shift, u) for f in domain) == baseline
            moves += len(domain)

    # A seven-label right vertex is a satisfying signed ternary clause.
    # Check every possible right-side query with positive probability at noise 1/4.
    trials = honest = 0
    for position in range(3):
        projections = [(corner >> position) & 1 for corner in range(1, 8)]
        inventories = [Counter(), Counter()]
        trimmed = [Counter(), Counter()]
        for f, g, h in product(range(4), range(128), range(128)):
            forced = sum(1 << i for i, bit in enumerate(projections) if not (f >> bit) & 1)
            difference = g ^ h
            if difference & forced != forced:
                continue
            weight = 4 ** forced.bit_count() * 3 ** (7 - difference.bit_count())
            collision = difference in (0, 127)
            if not difference:
                assert f == 3
            for shift in (0, 1):
                signed = translated_pivot(f, shift, 1)
                inventories[shift][signed] += weight
                if not collision:
                    trimmed[shift][signed] += weight
                for i, projection in enumerate(projections):
                    value = (((abs(signed) - 1) >> (projection ^ shift)) & 1) ^ (signed < 0)
                    assert value == (f >> projection) & 1
                    assert value or ((g | h) >> i) & 1
                    honest += 1
            trials += 1
        assert inventories[0] == inventories[1]
        assert set(inventories[0].values()) == {128 * 4 ** 7}
        assert trimmed[0] != trimmed[1]
    return moves, trials, honest


def proper_loss(rows, word):
    return sum(all(((word >> (abs(v) - 1)) & 1) == (v < 0) for v in clause)
               for clause in rows)


def adaptive_pin_test():
    # The first proof bit chooses which exposed bit to compare to the second proof bit.
    relation = ((1, 2, -3), (1, -2, 3), (-1, 2, -4), (-1, -2, 4))
    corners = tuple(product((1, -1), repeat=2))
    comparisons = 0
    for left, right in product((0, 1), repeat=2):
        pins = tuple((site if bit else -site, a * 5, b * 6)
                     for site, bit in ((3, left), (4, right)) for a, b in corners)
        rows = relation + pins
        for selector, guess in product((0, 1), repeat=2):
            costs = []
            for rest in range(16):
                word = selector + 2 * guess + 4 * rest
                loss = proper_loss(rows, word)
                best_disagreements = 0
                for clause in rows:
                    truths = sum(((((word >> (abs(v) - 1)) & 1) ^ (v < 0)) << j)
                                 for j, v in enumerate(clause))
                    best_disagreements += min((truths ^ label).bit_count() for label in range(1, 8))
                assert best_disagreements == loss
                comparisons += len(rows)
                costs.append(loss)
            assert min(costs) == (guess != (right if selector else left))
    return comparisons


def xor_packet(repetitions):
    base = tuple(clauses_for(((1, 2, 3),), 0)) * repetitions
    return base, tuple((-a, b, c) for a, b, c in base)


def marked_gap():
    header = connected_header(range(1, 7))
    markers = (marker_alternatives(4, 5, 6),) * 4
    packets = markers + (xor_packet(16),) * 2
    prints = [BalancedPacketPrint(header, packets, flag) for flag in (False, True)]
    offsets = [p.baseline for p in prints]
    results = Counter()
    readouts = physical = 0
    for word in product((0, 1), repeat=4):
        # Each of the two signs reads one MOD-3 gate, even on weight two.
        charges = tuple(int(sum(pair) % 3 == 1) for pair in (word[:2], word[2:]))
        choices = word + charges
        source = prints[0].source(choices)
        minimum = min(proper_loss(source, y) for y in range(256))
        expected = 16 * (sum(word) % 2)
        assert minimum == expected and (minimum == 0 or 32 * minimum >= 3 * len(source))
        results[minimum] += 1
        for p in prints:
            direct = IndexedNativePrint(source, p.decorated)
            assert direct.rows == p.baseline.rows and direct.fibers == p.baseline.fibers
            assert direct.removed == p.baseline.removed
            for i, bit in enumerate(word):
                j = p.marker_row(i)
                assert (direct.row(j)[2] > 0) == bit
                assert direct.row(j) == p.row(choices.__getitem__, j)
                readouts += 1
            rng = Random(936723)
            addresses = [rng.randrange(direct.rows) for _ in range(1000)]
            # Exercise the compact seams and local gates in each interval.
            for g in p.gate_starts:
                start = g * 124 * 16 * direct.block_size
                addresses.extend([start - 1, start])
            for j in addresses:
                assert p.row(choices.__getitem__, j) == direct.row(j)
                physical += 1
            baseline = 4 * len(direct.invert)
            threshold = F(32 * baseline + 3 * len(source), 32 * direct.rows)
            optimum = F(baseline + 2 * minimum, direct.rows)
            if minimum:
                assert optimum > threshold + F(1, 2 ** 26)
            else:
                assert optimum + F(1, 2 ** 27) < threshold - F(1, 2 ** 26)
    return dict(results), [t.rows for t in offsets], readouts, physical


def permuted_names():
    # Unlike an input marker, these packets permute several left names.
    choices = []
    for shift in (0, 1, 2, 3):
        choices.append(tuple((translated_pivot(f, shift, 2),
                              9 if f & 1 else -9, 10 if f & 2 else -10)
                             for f in range(16)))
    header = connected_header(range(1, 11))
    packets = (choices, choices, marker_alternatives(8, 9, 10))
    prints = [BalancedPacketPrint(header, packets, flag) for flag in (False, True)]
    templates = [print_native(((1, 2, 3),), flag) for flag in (False, True)]
    count = 0
    for selected in ((0, 0, 0), (3, 1, 0), (2, 3, 1)):
        lift = compile_formula(prints[0].source(selected))
        for p, (anchor, last, (template,)) in zip(prints, templates, strict=True):
            rng = Random(51234)
            for _ in range(5000):
                j = rng.randrange(p.baseline.rows)
                expected = literal_from_group(lift, j, template, last - anchor)
                assert p.row(selected.__getitem__, j) == expected
                count += 1
    try:
        BalancedPacketPrint(header, [(((1, 9, 10),), ((-1, 9, 10),))], False)
    except ValueError as error:
        assert "multiplicities" in str(error)
    else:
        raise AssertionError("unbalanced packet accepted")
    return count


def sensitivity_control():
    # Every cube edge changes one of eight rows, and toggles min loss by exactly one.
    full = tuple(product((1, -1), (2, -2), (3, -3)))
    satisfiable = full[:-1] + full[:1]
    totals = []
    for n in range(2, 9):
        sources = [full if w.bit_count() & 1 else satisfiable for w in range(1 << n)]
        minima = [min(proper_loss(s, x) for x in range(8)) for s in sources]
        changed = 0
        for w, s in enumerate(sources):
            for i in range(n):
                other = w ^ (1 << i)
                unequal = sum(a != b for a, b in zip(s, sources[other]))
                assert unequal == abs(minima[w] - minima[other]) == 1
                changed += unequal
        totals.append(changed)
    return sum(totals)


def prime_power_gates():
    checks = 0
    for p, exponent in product((2, 3, 5), (1, 2, 3)):
        for weight in range(385):
            digits = [comb(weight, p ** i) % p for i in range(exponent)]
            assert sum(digit * p ** i for i, digit in enumerate(digits)) == weight % p ** exponent
            checks += 1
    return checks


if __name__ == "__main__":
    assert (F(1, 8) - F(3, 1024)) * F(64, 67) == F(125, 1072) > F(3, 32)
    print("Prime, message bits, code bits, minimum distance, codeword pairs:", code_distances())
    print("Translated left addresses, supported right queries, honest tests:", folded_packets())
    print("Adaptive tape-pin and satisfying clause-label comparisons:", adaptive_pin_test())
    print("Literal aligned parity edges:", sensitivity_control())
    print("Prime-power gate residue tests:", prime_power_gates())
    print("Actual planted/far losses, physical lengths, marker reads, row checks:", marked_gap())
    print("Independently compiled signed rows on the multiple-name permutations:", permuted_names())
