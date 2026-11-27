"""Integer phase controls on real minimized proper-clause losses, with word backtracking."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations

from affine_signature_advice import Formula, false_clause
from quantum_witness_selection import hashes, parity, walsh


def scatter(word, sites):
    return sum(((word >> j) & 1) << i for j, i in enumerate(sites))


def character_read(exponents):
    spectrum = walsh([(-1) ** (v % 2) for v in exponents])
    # Require positive amplitude one, not merely the right measurement probabilities.
    assert spectrum.count(len(spectrum)) == 1 and spectrum.count(0) == len(spectrum) - 1
    return spectrum.index(len(spectrum))


def signed(residue, bits):
    return residue - (1 << bits) if residue >= 1 << (bits - 1) else residue


def read_coefficients(evaluate, block_size, menu, width, delta):
    colors, shifts = hashes(block_size, menu)
    values = [evaluate(x) for x in range(1 << block_size)]
    bits = ((1 << width) * delta).bit_length()
    result = {}
    for c in sorted(set(colors)):
        rows = [row for row, color in zip(menu, colors) if color == c]
        weights = [(-1) ** parity(c & v) for v in range(len(shifts))]
        filtered = []
        for u in range(1 << block_size):
            total = sum(w * (values[h] - values[u ^ h]) for h, w in zip(shifts, weights))
            numerator, divisor = total << width, 2 * len(shifts)
            assert numerator % divisor == 0
            filtered.append(numerator // divisor)
        residues = {row: 0 for row in rows}
        for j in range(bits):
            exponents = []
            for u, value in enumerate(filtered):
                difference = value - sum(v * parity(u & row) for row, v in residues.items())
                assert difference % (1 << j) == 0
                exponents.append(difference // (1 << j))
            index = character_read(exponents)
            for row in rows:
                residues[row] |= parity(index & (row & -row)) << j
        result.update({row: signed(v, bits) for row, v in residues.items()})
    transform = walsh(values)
    for row in range(1, len(transform)):
        assert transform[row] * (1 << width) == result.get(row, 0) * len(values)
    return result


def optimize_matching(coefficients, block_size):
    # Each nonsingleton monomial in these controls is a disjoint pair.
    pairs = [row for row in coefficients if row.bit_count() == 2]
    covered = 0
    for row in pairs:
        assert not (covered & row)
        covered |= row
    groups = pairs + [1 << j for j in range(block_size) if not (covered & (1 << j))]
    energy, best = 0, 0
    for group in groups:
        sites = [j for j in range(block_size) if group >> j & 1]
        part = {row: v for row, v in coefficients.items() if row & group}
        assert all(row & group == row for row in part)
        candidates = [scatter(v, sites) for v in range(1 << len(sites))]
        score, assignment = min((sum(a * (-1) ** parity(x & row) for row, a in part.items()), x)
                                for x in candidates)
        energy += score
        best |= assignment
    return energy, best


def raw_path(target, frustrated):
    f = Formula()
    f.sites = 9
    for i in range(8):
        desired = parity(target & (3 << i))
        for shift in ([2, 3] if i in (2, 5) else [2]):
            other = (i + shift) % 9
            f.relation((i + 1, i + 2, other + 1), lambda a, b, c: a ^ b == desired)
    for left in (0, 3, 6):
        sites = (left, left + 1, 8)
        row = [(target >> i & 1) ^ int(i != 8) for i in sites]
        f.add(*(i + 1 if not v else -(i + 1) for i, v in zip(sites, row)))
    def pin(i, a, b, val):
        f.relation((i + 1, a + 1, b + 1), lambda x, y, z: x == val)
    pin(0, 3, 6, target & 1)
    pin(8, 1, 4, target >> 8 & 1)
    if frustrated:
        pin(8, 2, 5, (target >> 8 & 1) ^ 1)
    return f


def multilevel(frustrated):
    target = 0b011010101
    formula = raw_path(target, frustrated)
    counts = Counter(abs(lit) for clause in formula.clauses for lit in clause)
    delta = max(counts.values())
    layers = [[0, 1, 3, 4, 6, 7], [2, 5], [8]]
    pairs = [[3, 12, 48], [3], []]
    raw = [sum(false_clause(w, clause) for clause in formula.clauses) for w in range(512)]
    assert all(not a for mask, a in enumerate(walsh(raw)) if mask & 36 == 36)  # Sites 2 and 5.
    previous = raw.__getitem__
    records = []
    eliminated = []
    for block, interactions in zip(layers, pairs):
        menu = [1 << j for j in range(len(block))] + interactions
        width = max(row.bit_count() for row in menu)
        @lru_cache(None)
        def record(z, block=tuple(block), width=width, menu=tuple(menu), prev=previous):
            def evaluate(u):
                return prev(z | scatter(u, block))
            coefficients = read_coefficients(evaluate, len(block), menu, width, delta)
            energy, optimum = optimize_matching(coefficients, len(block))
            correction = energy - sum(coefficients.values())
            assert correction % (1 << width) == 0
            value = evaluate(0) + correction // (1 << width)
            assert value == evaluate(optimum)
            return value, optimum, coefficients
        records.append(record)
        previous = lambda z, r=record: r(z)[0]
        eliminated.extend(block)
        exterior = sorted(set(range(9)) - set(eliminated))
        for ext in range(1 << len(exterior)):
            z = scatter(ext, exterior)
            truth = min(raw[z | scatter(old, eliminated)] for old in range(1 << len(eliminated)))
            assert previous(z) == truth
    assert any(abs(v) % 2 == 1 for x in range(8)
               for v in records[0](scatter(x, [2, 5, 8]))[2].values())
    # Site 2 and site 5 have no shared original parity edge.
    fill = [records[1](z << 8)[2][3] for z in (0, 1)]
    assert any(fill)
    z = 0
    for block, record in zip(reversed(layers), reversed(records)):
        z |= scatter(record(z)[1], block)
    assert raw[z] == min(raw) == int(frustrated)
    return min(raw), z, fill


def affine_control():
    for slopes in ([-5, 0, 1, -2, 4], [3, 1, 0, -4, -3]):
        residues = [0] * len(slopes)
        bits = (2 * max(map(abs, slopes))).bit_length()
        values = [37 + sum(a * (u >> i & 1) for i, a in enumerate(slopes))
                  for u in range(1 << len(slopes))]
        for j in range(bits):
            exponents = []
            for u, v in enumerate(values):
                number = v - values[0] - sum(a * (u >> i & 1) for i, a in enumerate(residues))
                assert number % (1 << j) == 0
                exponents.append(number // (1 << j))
            index = character_read(exponents)
            for i in range(len(slopes)):
                residues[i] |= (index >> i & 1) << j
        assert list(map(lambda x: signed(x, bits), residues)) == slopes
        optimum = sum((a < 0) << i for i, a in enumerate(slopes))
        assert values[optimum] == min(values)


def unknown_matching_control():
    menus = set()
    for perm in permutations(range(4)):
        pairs = tuple((1 << i) | (1 << (4 + j)) for i, j in enumerate(perm))
        energies = [sum(parity(u & row) for row in pairs) for u in range(256)]
        spectrum = walsh(energies)
        assert {i for i, a in enumerate(spectrum) if i and a} == set(pairs)
        assert all(spectrum[row] == -128 for row in pairs)
        menus.add(tuple(sorted(pairs)))
    assert len(menus) == 24


def corrupted_affine_policy():
    # All 16 exteriors have a different minimizing word. Only that model entry is corrupted.
    size, bits = 16, 3
    weights = [1, 2, 2, 1]
    single_error_hit = Fraction((size - 2) ** 2, size ** 2)
    for z in range(size):
        base = 3 + z.bit_count()
        slopes = [-w if z >> i & 1 else w for i, w in enumerate(weights)]
        model = [base + sum(w * ((x ^ z) >> i & 1) for i, w in enumerate(weights))
                 for x in range(size)]
        actual = [val + (9 if x == z else 0) for x, val in enumerate(model)]
        probabilities = []
        for mask in range(size):
            shifted = [-s if mask >> i & 1 else s for i, s in enumerate(slopes)]
            residues = [0] * len(weights)
            hit = Fraction(1)
            for j in range(bits):
                # Conditional on earlier digits being correct. Bad divisibility uses floor.
                phase = []
                for u in range(size):
                    low = sum(a for i, a in enumerate(residues) if u >> i & 1)
                    digit = (actual[u ^ mask] - actual[mask] - low) // (1 << j)
                    phase.append((-1) ** (digit % 2))
                spectrum = walsh(phase)
                assert sum(a * a for a in spectrum) == size ** 2
                target = sum(((s >> j) & 1) << i for i, s in enumerate(shifted))
                hit *= Fraction(spectrum[target] ** 2, size ** 2)
                for i in range(len(weights)):
                    residues[i] |= ((target >> i) & 1) << j
            decoded = [signed(a, bits) * (-1 if mask >> i & 1 else 1)
                       for i, a in enumerate(residues)]
            selected = sum((s < 0) << i for i, s in enumerate(decoded))
            assert selected == z
            assert actual[selected] == base + 9 and model[selected] == base
            assert min(actual) == base + 1
            assert hit == (single_error_hit ** 3 if mask == z else single_error_hit)
            probabilities.append(hit)
        averaged = sum(probabilities) / size
        assert probabilities[z] < Fraction(1, 2) < Fraction(2, 3) < averaged
    return single_error_hit ** 3, averaged


if __name__ == "__main__":
    affine_control()
    unknown_matching_control()
    print("YES minimum, recovered raw word and conditional pair coefficients", multilevel(False))
    print("NO minimum, recovered raw word and conditional pair coefficients", multilevel(True))
    print("Full-table hit at bad mask and under uniform translation", corrupted_affine_policy())
