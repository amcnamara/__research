"""Verify common-key extraction, exact rank moments, and actual perfect printed words."""

from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from operator import and_, xor
from random import Random

from check_grouped_literal_lookups_for_folded_codewords import Fold
from check_sat_loss_at_five_row_junctions import print_native
from finding_codewords_in_the_explicit_masked_printer import (
    PolynomialMask, choose_key, complete_after_prefix, conditional_shortfall, fit_prefix_mask,
    key_space, measured_equations, probability, residual_lists)
from grouped_literal_lookups_for_folded_codewords import LookupChart, LookupRow
from relative_quotient_padding import irreducible
from witness_pencils import gf_mul
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def transversal(field, count):
    if count > field.size or field.degree + 1 < field.fold:
        raise ValueError("insufficient transversal evaluations")
    factors = field.lagrange(field.points[:field.fold])
    words = [field.codeword(field.unfold((z,)), factors) for z in range(count)]
    assert all(field.admissible(w) for w in words)
    assert all(len({w[i] for w in words}) == count for i in range(field.length))
    return words


def exact_keys(stats):
    field, mask = Fold(2, 1, 1, 0), PolynomialMask(irreducible(2), 4)
    words = transversal(field, 4)
    for h in range(256):
        read = lambda j, i, z: h >> (4 * j + z) & 1
        equations = measured_equations(words[:3], 2, read, mask)
        key, selected = choose_key(mask, equations)
        assert all((mask.evaluate(key, words[v][0]) ^ read(j, 0, words[v][0])) & 1
                   for j, v in enumerate(selected))
        stats["complete two-repetition tables solved with one actual key"] += 1
        if h % 17:
            continue
        for fixed in range(mask.key_bits + 1):
            prefix = (h ^ 91) % (1 << fixed)
            scores = []
            for suffix in range(1 << (mask.key_bits - fixed)):
                candidate = prefix | (suffix << fixed)
                counts = [sum((mask.evaluate(candidate, z) ^ read(j, 0, z)) & 1
                              for (z,) in words[:3]) for j in range(2)]
                scores.append(sum((2 * k - 3)**2 for k in counts))
                stats["complete-key score comparisons under prefixes"] += 1
            assert conditional_shortfall(equations, prefix, fixed) == Fraction(sum(scores), 4 * len(scores))


def independent_masks(stats):
    rng = Random(87153)
    for field in (Fold(2, 2, 1, 1), Fold(3, 3, 2, 3), Fold(4, 3, 3, 5)):
        mask = PolynomialMask(irreducible(field.bits * field.fold), 2 * field.length + 2)
        words = transversal(field, min(field.size, 32))
        for j in range(3):
            rhs = {(i, z): rng.randrange(2) for i in range(field.length)
                   for z in {w[i] for w in words}}
            rows = measured_equations(words, 1, lambda _j, i, z: rhs[i, z], mask)[0]
            for count in range(1, min(4, len(words)) + 1):
                # This mask guarantees 2*n+2 distinct symbol evaluations.
                # Only compare to full independence when the actual union fits.
                for chosen in list(combinations(range(min(len(words), 9)), count)):
                    symbols = {z for v in chosen for z in words[v]}
                    if len(symbols) > mask.coefficients:
                        continue
                    combined = sum((rows[v] for v in chosen), ())
                    assert probability(combined, 0, 0) == Fraction(1, 1 << (field.length * count))
                    stats["joint affine mask probabilities on folded words"] += 1
            for _ in range(24):
                key = rng.getrandbits(mask.key_bits)
                i, z = rng.randrange(field.length), rng.randrange(field.size)
                assert (mask.form(i, z) & key).bit_count() % 2 == mask.evaluate(key, z) >> i & 1
                stats["field mask evaluations against key parities"] += 1


def prefix_construction(stats):
    rng = Random(284361)
    for width in range(1, 8):
        for _ in range(32):
            secret = rng.getrandbits(width)
            rows = [(mask, (mask & secret).bit_count() % 2)
                    for mask in (rng.getrandbits(width) for _ in range(width))]
            offset, directions = key_space(rows, width)
            exact = {key for key in range(1 << width)
                     if all((key & r).bit_count() % 2 == v for r, v in rows)}
            realized = {offset}
            for direction in directions:
                realized |= {x ^ direction for x in realized}
            assert exact == realized
            stats["affine mask spaces compared with all keys"] += 1
    for field, repetitions in ((Fold(3, 3, 2, 3), 2), (Fold(4, 5, 3, 10), 2)):
        mask = PolynomialMask(irreducible(field.bits * field.fold), 2 * (field.length + 1))
        start = (field.degree + 1) // field.fold - 1
        factors = field.lagrange(field.points[:(start + 1) * field.fold])
        def complete(prefix, z):
            return field.codeword(field.unfold((*prefix, z)), factors)
        for _ in range(3):
            table = [[rng.getrandbits(field.size) for _ in range(field.length)]
                     for _ in range(repetitions)]
            touched = set()
            def read(j, i, z):
                touched.add((j, i, z))
                return table[j][i] >> z & 1
            panel, prefixes, space = fit_prefix_mask(mask, field.length, start, repetitions, read)
            lists = residual_lists(prefixes, panel, field.length, field.size, complete)
            amount = len(lists[0])
            for prefix, words in zip(prefixes, lists):
                assert all(word[:start] == tuple(prefix) and field.admissible(word) for word in words)
                assert all(len({w[i] for w in words}) == amount for i in range(start, field.length))
                stats["residual interpolated words checked against full code membership"] += amount
            key, words = complete_after_prefix(mask, start, lists, read, space)
            assert len(touched) == repetitions * (start * len(panel) + (field.length - start) * amount)
            stats["nonadaptive bit addresses within the two measured rounds"] += len(touched)
            for j, word in enumerate(words):
                assert all(read(j, i, z) ^ (mask.evaluate(key, z) >> i & 1) for i, z in enumerate(word))
                stats["verified masked full words after fixing prefix blocks"] += 1


def multiply(chart, left, right, modulus):
    out = [-chart.one] * len(left)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            ab = chart.gate(and_, a, b)
            monomial = gf_mul(1 << i, 1 << j, modulus)
            for k in range(len(out)):
                if monomial >> k & 1:
                    out[k] = chart.gate(xor, out[k], ab)
    return out


def full_formula(field, mask, repetitions, group):
    width = field.fold * field.bits
    named = mask.key_bits + repetitions * field.length * width
    chart = LookupChart(named)
    coefficients = [list(range(1 + j * width, 1 + (j + 1) * width)) for j in range(mask.coefficients)]
    for j in range(repetitions):
        start = 1 + mask.key_bits + j * field.length * width
        scalar = [list(range(start + i * field.bits, start + (i + 1) * field.bits))
                  for i in range(len(field.points))]
        for pos in range(field.degree + 1, len(field.points)):
            for k in range(field.bits):
                terms = [scalar[i][b] for i, a in enumerate(field.factors[pos])
                         for b in range(field.bits) if field.mul[a][1 << b] >> k & 1]
                diff = reduce(lambda a, b: chart.gate(xor, a, b), terms, scalar[pos][k])
                chart.require_when_active(-diff)
        for i in range(field.length):
            digits = list(range(start + i * width, start + (i + 1) * width))
            value = coefficients[-1]
            for coeff in reversed(coefficients[:-1]):
                mul = multiply(chart, value, digits, mask.modulus)
                value = [chart.gate(xor, a, b) for a, b in zip(mul, coeff)]
            chart.add_lookup(digits, -value[i], group, j * field.length + i)
    return chart


def native_solutions(stats):
    rng = Random(13379)
    for field, repetitions, group in ((Fold(2, 1, 2, 1), 2, 3),
                                      (Fold(3, 2, 1, 1), 2, 2)):
        mask = PolynomialMask(irreducible(field.bits * field.fold), 2 * (field.length + 1))
        count = repetitions * ((1 << field.length) - 1) + 1
        candidates = transversal(field, count)
        table = [[rng.getrandbits(field.size) for _ in range(field.length)] for _ in range(repetitions)]
        actual = lambda j, i, z: table[j][i] >> z & 1
        chart = full_formula(field, mask, repetitions, group)
        rows = chart.print(lambda site: actual(*divmod(site[0], field.length), site[1]))
        lookup = {}
        for row, descriptor in enumerate(chart.rows):
            if isinstance(descriptor, LookupRow):
                reverse = {site: pattern for pattern, site in enumerate(
                    descriptor.matches[:1 << len(descriptor.addresses)])}
                assert len(reverse) == 1 << len(descriptor.addresses)
                for bit, (coordinate, z) in enumerate(descriptor.addresses):
                    lookup[(*divmod(coordinate, field.length), z)] = row, reverse, bit
        for mode in (False, True):
            _, _, blocks = print_native(rows, mode)
            def printed(j, i, z):
                block, reverse, bit = lookup[j, i, z]
                # In the first row of the third five-row group the original
                # signed third literal is the third entry, also after decoration.
                signed = blocks[block][2 * (5 + 2 * int(mode))][2]
                assert signed == rows[block][2]
                answer = reverse[signed] >> bit & 1
                assert answer == actual(j, i, z)
                stats["table bits recovered from supplied native row numbers"] += 1
                return answer
            equations = measured_equations(candidates, repetitions, printed, mask)
            key, chosen = choose_key(mask, equations)
            solutions = [(key, [candidates[index] for index in chosen])]
            start = (field.degree + 1) // field.fold - 1
            if start:
                factors = field.lagrange(field.points[:(start + 1) * field.fold])
                panel, prefixes, space = fit_prefix_mask(mask, field.length, start, repetitions, printed)
                lists = residual_lists(prefixes, panel, field.length, field.size,
                                       lambda prefix, z: field.codeword(field.unfold((*prefix, z)), factors))
                solutions.append(complete_after_prefix(mask, start, lists, printed, space))
            for key, words in solutions:
                raw = key
                position = mask.key_bits
                for j, word in enumerate(words):
                    assert field.admissible(word)
                    for i, symbol in enumerate(word):
                        assert actual(j, i, symbol) ^ (mask.evaluate(key, symbol) >> i & 1)
                        raw |= symbol << position
                        position += field.bits * field.fold
                witness = chart.section(raw, True)
                for anchor in (0, 1):
                    physical = lift_word(rows, witness, mode, anchor, False)
                    assert all(any((physical >> (abs(x) - 1) & 1) ^ (x < 0) for x in row)
                               for block in blocks for row in block)
                    stats["verified native rows of reconstructed complete perfect words"] += sum(map(len, blocks))
                    stats["complete perfect native words from the supplied print"] += 1


def main():
    stats = Counter()
    exact_keys(stats)
    independent_masks(stats)
    prefix_construction(stats)
    native_solutions(stats)
    for label, count in stats.items():
        print(f"{label}: {count:,}")


if __name__ == "__main__":
    main()
