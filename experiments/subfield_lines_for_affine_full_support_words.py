"""Construct indexed syndrome words on two disjoint bases over a proper extension."""

from functools import lru_cache
from math import prod

from full_support_on_regular_column_directions import echelon
from selecting_nonseparating_matchings import common_basis


class ExtensionField:
    """Use the polynomial basis of a supplied monic irreducible, low coefficients first."""

    def __init__(self, prime, modulus):
        if len(modulus) < 3 or modulus[-1] != 1:
            raise ValueError("a proper extension and a monic modulus are required")
        self.p = prime
        self.modulus = tuple(modulus)
        self.degree = len(modulus) - 1
        self.powers = tuple(prime**i for i in range(self.degree))
        self.order = prime**self.degree

    def pack(self, digits):
        return sum((a % self.p)*b for a, b in zip(digits, self.powers))

    @lru_cache(maxsize=8192)
    def digits(self, a):
        return tuple(a // b % self.p for b in self.powers)

    @lru_cache(maxsize=32768)
    def add(self, a, b):
        return self.pack(x+y for x, y in zip(self.digits(a), self.digits(b)))

    @lru_cache(maxsize=8192)
    def neg(self, a):
        return self.pack(-x for x in self.digits(a))

    @lru_cache(maxsize=32768)
    def mul(self, a, b):
        coeff = [0]*(2*self.degree-1)
        for i, x in enumerate(self.digits(a)):
            for j, y in enumerate(self.digits(b)):
                coeff[i+j] += x*y
        for i in range(len(coeff)-1, self.degree-1, -1):
            lead = coeff[i] % self.p
            for j, c in enumerate(self.modulus[:-1]):
                coeff[i-self.degree+j] -= lead*c
        return self.pack(coeff)

    @lru_cache(maxsize=8192)
    def inv(self, a):
        if not a:
            raise ZeroDivisionError("zero field element")
        x, power, result = a, self.order-2, 1
        while power:
            if power & 1:
                result = self.mul(result, x)
            x = self.mul(x, x)
            power >>= 1
        return result

    def dot(self, a, b):
        total = 0
        for x, y in zip(a, b):
            total = self.add(total, self.mul(x, y))
        return total

    def reduce(self, rows, width):
        rows = [list(row) for row in rows]
        pivots = []
        for j in range(width):
            i = len(pivots)
            k = next((k for k in range(i, len(rows)) if rows[k][j]), None)
            if k is None:
                continue
            rows[i], rows[k] = rows[k], rows[i]
            scale = self.inv(rows[i][j])
            rows[i] = [self.mul(scale, x) for x in rows[i]]
            for k, row in enumerate(rows):
                if k != i and row[j]:
                    factor = self.neg(row[j])
                    rows[k] = [self.add(x, self.mul(factor, y)) for x, y in zip(row, rows[i])]
            pivots.append(j)
        return rows, pivots


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def two_bases(field, rows, blocked):
    r = len(rows)
    ground = {(role, j) for j, values in enumerate(blocked)
              for role, limit in ((0, field.p), (1, field.order//field.p))
              if len(values) < limit}

    def independent(sites):
        for role in range(2):
            cols = sorted(j for a, j in sites if a == role)
            if len(cols) > r:
                return False
            _, pivots = field.reduce(([row[j] for j in cols] for row in rows), len(cols))
            if len(pivots) != len(cols):
                return False
        return True

    paired = common_basis(ground, independent, lambda sites: len({j for _, j in sites}) == len(sites))
    if len(paired) != 2*r:
        return None
    return [sorted(i for a, i in paired if a == role) for role in range(2)]


def complement_value(blocked, index):
    for hole in sorted(blocked):
        if hole > index:
            break
        index += 1
    return index


def project_columns(field, matrix, candidates):
    mixed = [row[:] for row in matrix]
    steps = []
    for j, choices in enumerate(candidates):
        original = [row[j] for row in mixed]
        for step in choices:
            for i, v in enumerate(original):
                mixed[i][j] = field.mul(v, step) % field.p
            if len(field.reduce(mixed, len(mixed))[1]) == len(mixed):
                steps.append(step)
                break
        else:
            raise ArithmeticError("independent coordinate column missing")
    return steps, mixed


class SubfieldChart:
    """Independent pivot projections, safe free lines and unrestricted exterior letters."""

    def __init__(self, field, normalized, target_map, consistency, bases, blocked,
                 pivot_forms=None, direction_bases=None):
        self.field = field
        self.rows = normalized
        self.target_map = target_map
        self.consistency = consistency
        self.pivots, self.free = bases
        r = len(self.pivots)
        self.forms = tuple(pivot_forms) if pivot_forms is not None else (1,)*r
        candidates = direction_bases if direction_bases is not None else [field.powers]*r
        self.outside = sorted(set(range(len(blocked))) - set(self.pivots) - set(self.free))
        mixed = [[field.mul(form, row[j]) for j in self.free] for form, row in zip(self.forms, normalized)]
        self.directions, mixed = project_columns(field, mixed, candidates)
        unit = identity(r)
        inverted, _ = echelon([row+e for row, e in zip(mixed, unit)], r, field.p)
        self.inverse = [row[r:] for row in inverted]
        holes = [{field.mul(form, a) % field.p for a in blocked[j]} for j, form in zip(self.pivots, self.forms)]
        holes += [{field.mul(field.inv(step), a)//field.p for a in blocked[j]}
                  for j, step in zip(self.free, self.directions)]
        holes += [blocked[j] for j in self.outside]
        self.holes = holes
        self.sizes = [limit-len(excluded) for limit, excluded in zip(
            [field.p]*r+[field.order//field.p]*r+[field.order]*len(self.outside), holes)]
        self.count = prod(self.sizes)

    def word(self, target, index=0):
        expected = len(self.target_map) + len(self.consistency)
        if len(target) != expected:
            raise ValueError("syndrome dimension differs from the matrix height")
        if index < 0 or index >= self.count:
            raise IndexError("word index outside this chart")
        field = self.field
        if any(field.dot(row, target) for row in self.consistency):
            return None
        rhs = [field.dot(row, target) for row in self.target_map]
        r = len(self.pivots)
        labels = []
        for size, excluded in zip(self.sizes, self.holes):
            index, digit = divmod(index, size)
            labels.append(complement_value(excluded, digit))
        result = [0]*len(labels)
        for j, letter in zip(self.outside, labels[2*r:]):
            result[j] = letter
        for j, step, line in zip(self.free, self.directions, labels[r:2*r]):
            result[j] = field.mul(step, field.p*line)
        residual = [field.add(b, field.neg(field.dot(row, result))) for b, row in zip(rhs, self.rows)]
        requested = [(field.mul(form, value) % field.p - label) % field.p
                     for form, value, label in zip(self.forms, residual, labels)]
        params = [sum(a*b for a, b in zip(row, requested)) % field.p for row in self.inverse]
        for j, step, param in zip(self.free, self.directions, params):
            result[j] = field.add(result[j], field.mul(step, param))
        pivots = [field.add(b, field.neg(field.dot(row, result))) for b, row in zip(rhs, self.rows)]
        for j, letter in zip(self.pivots, pivots):
            result[j] = letter
        return tuple(result)

    def index_of(self, word):
        """Recover the labels of a complete word; the syndrome is checked separately."""
        f = self.field
        params = [f.mul(form, word[j]) % f.p for j, form in zip(self.pivots, self.forms)]
        params += [f.mul(f.inv(t), word[j])//f.p for j, t in zip(self.free, self.directions)]
        params += [word[j] for j in self.outside]
        index = 0
        for i in reversed(range(len(params))):
            if params[i] in self.holes[i]:
                return None
            index = index*self.sizes[i] + params[i] - sum(h < params[i] for h in self.holes[i])
        return index


def prepare(field, matrix, forbidden):
    """Find eligible disjoint bases from the actual matrix and explicit forbidden lists."""
    blocked = tuple(frozenset(site) for site in forbidden)
    m = len(blocked)
    if any(len(row) != m for row in matrix):
        raise ValueError("matrix width must match the site lists")
    if any(a < 0 or a >= field.order for s in blocked for a in s):
        raise ValueError("forbidden letter outside the represented field")
    if any(len(s) == field.order for s in blocked):
        return None
    unit = identity(len(matrix))
    reduced, indices = field.reduce((list(row)+e for row, e in zip(matrix, unit)), m)
    r = len(indices)
    rows = [row[:m] for row in reduced[:r]]
    bases = two_bases(field, rows, blocked)
    if bases is None:
        return None
    selected, _ = bases
    normalized, _ = field.reduce(([row[j] for j in selected]+row for row in reduced[:r]), r)
    return SubfieldChart(field, [row[r:r+m] for row in normalized],
                         [row[r+m:] for row in normalized], [row[m:] for row in reduced[r:]],
                         bases, blocked)


def annihilator(vectors, width, prime):
    rows, pivots = echelon(vectors, width, prime)
    j = next(j for j in range(width) if j not in pivots)
    result = [0]*width
    result[j] = 1
    for row, i in zip(rows, pivots):
        result[i] = -row[j] % prime
    return result


def avoid_hyperplanes(forms, prime):
    """Avoid at most p homogeneous hyperplanes on the slice where the first form is one."""
    first = forms[0]
    if len(forms) > prime:
        raise ValueError("too many hyperplanes")
    pivot = next(i for i, a in enumerate(first) if a)
    inv = pow(first[pivot], -1, prime)
    x = [0]*len(first)
    x[pivot] = inv
    def dot(a, b):
        return sum(c*d for c, d in zip(a, b)) % prime
    for j, row in enumerate(forms[1:], 1):
        if dot(row, x):
            continue
        for k in range(len(x)):
            d = [0]*len(x)
            d[k] = 1
            d[pivot] = (d[pivot]-first[k]*inv) % prime
            if dot(row, d):
                break
        else:
            raise ArithmeticError("a nonzero multiple of the first form vanished")
        excluded = {(-dot(a, x)*pow(speed, -1, prime)) % prime
                    for a in forms[1:j+1] if (speed := dot(a, d))}
        c = complement_value(excluded, 0)
        x = [(a+c*b) % prime for a, b in zip(x, d)]
    return x


def cover_words(base, forbidden, words):
    """Choose a chart containing up to p-1 specified valid words with singleton exclusions."""
    f = base.field
    if not 1 <= len(words) < f.p:
        raise ValueError("the simultaneous cover needs between one and p-1 input words")
    if any(len(w) != len(forbidden) or any(a == b for a, b in zip(w, forbidden)) for w in words):
        raise ValueError("each supplied word must avoid every excluded letter")
    forms = []
    for j in base.pivots:
        differences = [f.add(word[j], f.neg(forbidden[j])) for word in words]
        linear = [[f.mul(t, v) % f.p for t in f.powers] for v in differences]
        forms.append(f.pack(avoid_hyperplanes(linear, f.p)))
    bases = []
    for j in base.free:
        diffs = [f.digits(f.add(word[j], f.neg(forbidden[j]))) for word in words]
        exclusions = [annihilator([v], f.degree, f.p) for v in diffs]
        directions = []
        for _ in range(f.degree):
            remaining = annihilator(directions, f.degree, f.p)
            directions.append(avoid_hyperplanes(exclusions+[remaining], f.p))
        bases.append([f.pack(v) for v in directions])
    return SubfieldChart(f, base.rows, base.target_map, base.consistency, (base.pivots, base.free),
                         [{v} for v in forbidden], forms, bases)


def prescribed_line_word(field, matrix, rhs, pivot_bans, origins, steps):
    """Solve y + M x = b on arbitrary prescribed affine prime-field lines for x."""
    r = len(rhs)
    if (any(len(row) != r for row in matrix) or any(len(s) != r for s in (matrix, pivot_bans, origins, steps))
            or not all(steps)):
        raise ValueError("an invertible square block and nonzero line directions are required")
    scaled_t = [[field.mul(t, matrix[i][j]) for i in range(r)] for j, t in enumerate(steps)]
    forms, prime_t = project_columns(field, scaled_t, [field.powers]*r)
    reduced_rhs = []
    for i, form in enumerate(forms):
        bans = {field.mul(form, b) % field.p for b in pivot_bans[i]}
        if len(bans) == field.p:
            return None
        required = complement_value(bans, 0)
        b = field.add(rhs[i], field.neg(field.dot(matrix[i], origins)))
        reduced_rhs.append((field.mul(form, b) % field.p-required) % field.p)
    system = [list(row)+[b] for row, b in zip(zip(*prime_t), reduced_rhs)]
    eliminated, pivots = echelon(system, r, field.p)
    assert len(pivots) == r
    x = [field.add(a, field.mul(t, row[-1])) for a, t, row in zip(origins, steps, eliminated)]
    y = [field.add(b, field.neg(field.dot(row, x))) for row, b in zip(matrix, rhs)]
    return tuple(y), tuple(x)
