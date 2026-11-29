"""Folded field interpolation, independent oracle bits and grouped literal lookups."""

from collections import Counter
from functools import reduce
from itertools import product
from operator import xor
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from grouped_literal_lookups_for_folded_codewords import LookupChart, LookupRow
from relative_quotient_padding import irreducible
from witness_pencils import gf_mul
from zero_loss_moments_on_the_printed_five_row_source import lift_word


class Fold:
    def __init__(self, bits, length, fold, degree):
        self.bits, self.length, self.fold, self.degree = bits, length, fold, degree
        q = self.q = 1 << bits
        modulus = irreducible(bits)
        self.mul = [[gf_mul(a, b, modulus) for b in range(q)] for a in range(q)]
        for g in range(2, q):
            points = [1]
            while self.mul[points[-1]][g] != 1:
                points.append(self.mul[points[-1]][g])
            if len(points) == q - 1:
                break
        assert len(points) == q - 1 and fold * length <= len(points)
        self.points = points[:fold * length]
        self.size = q**fold
        self.factors = self.lagrange(self.points[:degree + 1])

    def lagrange(self, nodes):
        result = []
        for x in self.points:
            row = []
            for i, z in enumerate(nodes):
                top = bottom = 1
                for j, other in enumerate(nodes):
                    if j != i:
                        top = self.mul[top][x ^ other]
                        bottom = self.mul[bottom][z ^ other]
                row.append(self.mul[top][self.mul[bottom].index(1)])
            result.append(row)
        return result

    def codeword(self, initial, factors=None):
        coefficients = self.factors if factors is None else factors
        flat = [reduce(xor, (self.mul[x][a] for x, a in zip(row, initial)), 0)
                for row in coefficients]
        return tuple(sum(flat[i + j] << (self.bits * j) for j in range(self.fold))
                     for i in range(0, len(flat), self.fold))

    def unfold(self, word):
        return tuple((z >> (self.bits * j)) % self.q for z in word for j in range(self.fold))

    def admissible(self, word):
        return self.codeword(self.unfold(word)[:self.degree + 1]) == tuple(word)


def isolation(stats):
    rng = Random(415725)
    for field in (Fold(2, 3, 1, 1), Fold(3, 3, 2, 3), Fold(4, 5, 3, 10)):
        reserve = min(field.fold, (field.degree + 1 - field.fold) // (field.length - 1))
        if reserve == 0:
            continue
        cutoff = field.q**reserve
        for i in range(field.length):
            block = field.points[i * field.fold:(i + 1) * field.fold]
            others = [x for j, x in enumerate(field.points)
                      if j // field.fold != i and j % field.fold < reserve]
            factors = field.lagrange(block + others)
            edgelist = [rng.getrandbits(field.size) for _ in range(field.length)]
            for z in range(field.size):
                if z % cutoff == 0:
                    continue
                initial = field.unfold((z,)) + (0,) * len(others)
                w = field.codeword(initial, factors)
                assert field.admissible(w) and w[i] == z
                exposed = [(j, x) for j, x in enumerate(w) if x % cutoff != 0]
                assert exposed == [(i, z)]
                table_result = all(not x % cutoff or (edgelist[j] >> x & 1)
                                   for j, x in enumerate(w))
                assert bool(table_result) == bool(edgelist[i] >> z & 1)
                stats["independent truth coordinates exposed by actual field codewords"] += 1


def satisfiable(rows, fixed):
    """An independent unit-propagating Boolean tree, including both global pads."""
    rows = tuple(tuple(row) for row in rows)
    def search(current, literals):
        while literals:
            literal = literals.pop()
            shortened = []
            for row in current:
                if literal in row:
                    continue
                if -literal in row:
                    row = tuple(x for x in row if x != -literal)
                    if not row:
                        return False
                    if len(row) == 1:
                        literals.append(row[0])
                shortened.append(row)
            current = shortened
        if not current:
            return True
        choice = min(current, key=len)[0]
        return search(current, [choice]) or search(current, [-choice])
    return search(rows, list(fixed))


def individual_lookups(stats):
    for width in range(1, 5):
        size = 1 << width
        for r in range(1, min(size, 6) + 1):
            chart = LookupChart(width + 1)
            chart.add_lookup(tuple(range(1, width + 1)), width + 1, r, 0)
            for table in (0, 12, 45, 632, 39154):
                read = lambda site: table >> site[1] & 1
                rows = chart.print(read)
                assert all(len(set(map(abs, row))) == 3 for row in rows)
                masks = literal_masks(rows)
                group_rows = [row for row in chart.rows if isinstance(row, LookupRow)]
                assert sum(len(row.addresses) for row in group_rows) == size
                for name in range(2 * size):
                    z = name % size
                    good = read((0, z)) == name // size
                    assert loss(masks, chart.section(name, good)) == 1 - good
                    assert loss(masks, chart.section(name, False)) == 1
                    stats["named lookup words and disabled sections"] += 1
                    if width <= 2:
                        fixed = [i if name >> (i - 1) & 1 else -i for i in range(1, width + 2)]
                        assert satisfiable(rows, fixed) == good
                        stats["exact arbitrary-private SAT decisions"] += 1


def chart_for(field, r):
    # Name consists of one mask key followed by all folded code symbols.
    symbol_bits = field.fold * field.bits
    named = 1 + field.length * symbol_bits
    chart = LookupChart(named)
    scalar = [[2 + i * field.bits + j for j in range(field.bits)] for i in range(len(field.points))]
    for pos in range(field.degree + 1, len(field.points)):
        for bit in range(field.bits):
            difference = scalar[pos][bit]
            for j, coeff in enumerate(field.factors[pos]):
                for k in range(field.bits):
                    if field.mul[coeff][1 << k] >> bit & 1:
                        difference = chart.gate(xor, difference, scalar[j][k])
            chart.require_when_active(-difference)
    for i in range(field.length):
        digits = tuple(2 + i * symbol_bits + j for j in range(symbol_bits))
        # f_key(z)_i = key XOR lowbit(z) XOR parity(i); accept if H XOR f = 1.
        expected = chart.gate(xor, 1, digits[0])
        expected = expected if i % 2 else -expected
        chart.add_lookup(digits, expected, r, i)
    return chart


def complete_prints(stats):
    rng = Random(771249)
    for field, r in ((Fold(2, 3, 1, 1), 1), (Fold(2, 3, 1, 1), 3),
                     (Fold(3, 2, 2, 2), 2)):
        chart = chart_for(field, r)
        for _ in range(3):
            key = rng.randrange(2)
            codeword = field.codeword(tuple(rng.randrange(field.q) for _ in range(field.degree + 1)))
            malformed = (*codeword[:-1], codeword[-1] ^ 1)
            assert not field.admissible(malformed)
            for word in (codeword, malformed):
                name = key | sum(z << (1 + i * field.bits * field.fold) for i, z in enumerate(word))
                for edit in (False, True):
                    def read(site):
                        i, z = site
                        return 1 ^ key ^ (z & 1) ^ (i & 1) ^ (edit and i == 0 and z == word[0])
                    rows = chart.print(read)
                    valid = field.admissible(word) and not edit
                    for enabled in sorted({False, valid}):
                        raw = chart.section(name, enabled)
                        assert loss(literal_masks(rows), raw) == 1 - enabled
                        for mode, anchor in product((False, True), range(2)):
                            _, _, blocks = print_native(rows, mode)
                            complete = lift_word(rows, raw, mode, anchor, False)
                            alternative = chart.print(lambda site: 1 - read(site))
                            assert lift_word(alternative, raw, mode, anchor, False) == complete
                            # Evaluate the complete physical word literally; no estimated energies.
                            failures = sum(not any((complete >> (abs(lit) - 1) & 1) ^ (lit < 0)
                                                   for lit in row)
                                           for block in blocks for row in block)
                            assert failures == 1 - enabled
                            stats["actual rows on true masked folded-code native prints"] += sum(map(len, blocks))
                        stats["full raw, bare and decorated witness sections"] += 1


def budgets(stats):
    for bits in (2, 4, 8, 16, 32, 64, 128):
        size = 1 << bits
        for r in range(1, min(190, size) + 1):
            groups = (size + r - 1) // r
            split = (groups - 1).bit_length() // 2
            low = 1 << split
            high = (groups + low - 1) // low
            assert groups * r >= size and (groups - 1) * r < size
            assert low * high >= groups and low + high <= 4 * (1 << ((bits + 1) // 2))
            # On large alphabets use a fixed fraction of the address length
            # when r exceeds the economical explicit-pattern range.
            effective = min(r, max(1, bits // 2))
            overhead = 64 * ((1 << ((bits + 1) // 2)) + effective * (1 << effective) + bits**3)
            total = (size + effective - 1) // effective + overhead
            if bits >= 64:
                assert total <= 3 * ((size + min(r, bits) - 1) // min(r, bits))
            stats["group sizes, root partitions and finite asymptotic budgets"] += 1


def main():
    stats = Counter()
    isolation(stats)
    individual_lookups(stats)
    complete_prints(stats)
    budgets(stats)
    for key, value in stats.items():
        print(f"{key}: {value:,}")


if __name__ == "__main__":
    main()
