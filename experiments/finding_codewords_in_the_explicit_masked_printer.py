"""Choose one shared linear mask and valid folded codewords on explicit tables."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations

from witness_pencils import gf_mul


@dataclass(frozen=True)
class PolynomialMask:
    modulus: int
    coefficients: int

    @property
    def bits(self):
        return self.modulus.bit_length() - 1

    @property
    def key_bits(self):
        return self.bits * self.coefficients

    @cache
    def form(self, position, symbol):
        """The selected output bit is the parity of these key coordinates."""
        if not 0 <= position < self.bits:
            raise ValueError("mask output position outside the field representation")
        power = 1
        result = 0
        for i in range(self.coefficients):
            for j in range(self.bits):
                bit = gf_mul(1 << j, power, self.modulus) >> position & 1
                result |= bit << (i * self.bits + j)
            power = gf_mul(power, symbol, self.modulus)
        return result

    def evaluate(self, key, symbol):
        value = 0
        limit = (1 << self.bits) - 1
        for j in reversed(range(self.coefficients)):
            value = gf_mul(value, symbol, self.modulus) ^ ((key >> (j * self.bits)) & limit)
        return value


def probability(equations, prefix, fixed):
    basis = {}
    for mask, answer in equations:
        answer ^= (mask & prefix).bit_count() & 1
        mask >>= fixed
        while mask:
            leading = mask.bit_length()
            if leading not in basis:
                basis[leading] = mask, answer
                break
            other, value = basis[leading]
            mask ^= other
            answer ^= value
        else:
            if answer:
                return Fraction(0)
    return Fraction(1, 1 << len(basis))


def measured_equations(words, repetitions, read, mask):
    """Read exactly the published verifier entries at the proposed codewords."""
    return [[tuple((mask.form(i, symbol), 1 ^ read(j, i, symbol))
                   for i, symbol in enumerate(word)) for word in words]
            for j in range(repetitions)]


def conditional_shortfall(equations, prefix, fixed):
    length = len(equations[0][0])
    mean = Fraction(len(equations[0]), 1 << length)
    result = len(equations) * mean**2
    for rows in equations:
        singles = sum(probability(row, prefix, fixed) for row in rows)
        pairs = sum(probability(a + b, prefix, fixed) for a, b in combinations(rows, 2))
        result += (1 - 2 * mean) * singles + 2 * pairs
    return result


def choose_coordinates(key_bits, equations):
    width = len(equations[0][0])
    mean = Fraction(len(equations[0]), 1 << width)
    cost = conditional_shortfall(equations, 0, 0)
    if cost >= mean**2:
        raise ValueError("the second moment does not certify this candidate list")
    key = 0
    for i in range(key_bits):
        left = conditional_shortfall(equations, key, i + 1)
        right = 2 * cost - left
        if right < left:
            key |= 1 << i
            cost = right
        else:
            cost = left
    chosen = []
    for rows in equations:
        chosen.append(next(i for i, row in enumerate(rows)
                           if all((key & form).bit_count() % 2 == rhs for form, rhs in row)))
    return key, chosen


def choose_key(mask, equations):
    return choose_coordinates(mask.key_bits, equations)


def key_space(equations, width):
    """One solution and a basis of all directions, in free-coordinate order."""
    pivots = {}
    for row, answer in equations:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row ^ (1 << i), answer
                break
            other, value = pivots[i]
            row ^= other | (1 << i)
            answer ^= value
        else:
            if answer:
                raise ValueError("incompatible prescribed mask outputs")

    def solve(free, affine):
        key = free
        for i in sorted(pivots):
            other, value = pivots[i]
            key |= (((other & key).bit_count() & 1) ^ (value if affine else 0)) << i
        return key

    return solve(0, True), [solve(1 << i, False) for i in range(width) if i not in pivots]


def fit_prefix_mask(mask, length, fixed_blocks, repetitions, read):
    """Prescribe a common mask panel and one accepted prefix per repetition."""
    panel = tuple(range(repetitions.bit_length()))
    prefixes = [[] for _ in range(repetitions)]
    conditions = []
    for i in range(length):
        targets = [sum(read(j, i, z) << z for z in panel) for j in range(repetitions)] if i < fixed_blocks else []
        used = set(targets)
        mask_bits = next(pattern for pattern in range(1 << len(panel)) if pattern not in used)
        conditions.extend((mask.form(i, z), mask_bits >> z & 1) for z in panel)
        for target, chosen in zip(targets, prefixes):
            disagreement = mask_bits ^ target
            chosen.append((disagreement & -disagreement).bit_length() - 1)
    return panel, prefixes, key_space(conditions, mask.key_bits)


def residual_lists(prefixes, panel, length, alphabet, complete):
    start = len(prefixes[0])
    residual = length - start
    count = len(prefixes) * ((1 << residual) - 1) + 1
    bound = count + len(panel) * residual
    if bound > alphabet:
        raise ValueError("the alphabet does not meet the finite sufficient list bound")
    result = []
    for prefix in prefixes:
        words = []
        for parameter in range(bound):
            word = complete(prefix, parameter)
            if all(symbol not in panel for symbol in word[start:]):
                words.append(word)
                if len(words) == count:
                    break
        if len(words) != count:
            raise ValueError("the interpolation family does not supply the required transversal")
        result.append(words)
    return result


def complete_after_prefix(mask, start, candidate_lists, read, space):
    """Derandomize on the affine space of keys satisfying the prefix panel."""
    offset, directions = space

    @cache
    def restrict(form):
        return sum(((form & vector).bit_count() & 1) << i for i, vector in enumerate(directions))

    equations = []
    for j, candidates in enumerate(candidate_lists):
        group = []
        for word in candidates:
            tests = []
            for i in range(start, len(word)):
                form = mask.form(i, word[i])
                target = 1 ^ read(j, i, word[i]) ^ ((form & offset).bit_count() & 1)
                tests.append((restrict(form), target))
            group.append(tuple(tests))
        equations.append(group)
    free, chosen = choose_coordinates(len(directions), equations)
    key = offset
    for i, vector in enumerate(directions):
        if free >> i & 1:
            key ^= vector
    return key, [words[v] for words, v in zip(candidate_lists, chosen)]
