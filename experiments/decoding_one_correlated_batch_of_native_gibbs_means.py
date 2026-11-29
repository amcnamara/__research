"""Collect a single batch of native measurements and list-decode its correlated ternary replies."""

from collections import Counter
from fractions import Fraction
from functools import cache, reduce
from itertools import product
from math import comb, gcd

from full_support_on_regular_column_directions import echelon
from reprinting_ordinary_loss_at_binary_rank import proper_rows
from subfield_lines_for_affine_full_support_words import ExtensionField
from weak_literal_advice import polynomial_roots
from weak_numerical_lists_for_isolated_sat_measurements import (
    conditional_matrix, digits, dot, isolated_formula, printed_record, residue_print,
)


class TernaryField(ExtensionField):
    @property
    def q(self):
        return self.order

    def evaluate(self, coeffs, x):
        value = 0
        for c in reversed(coeffs):
            value = self.add(self.mul(value, x), c)
        return value

    def powers_of(self, x, length):
        values = [1]
        for _ in range(1, length):
            values.append(self.mul(values[-1], x))
        return values


def divides(poly, divisor):
    work = list(poly)
    for j in range(len(work)-len(divisor), -1, -1):
        lead = work[j+len(divisor)-1]
        for i, a in enumerate(divisor):
            work[j+i] = (work[j+i]-lead*a) % 3
    return not any(work)


@cache
def ternary_field(degree):
    if degree < 2:
        raise ValueError("use a proper ternary extension")
    divisors = [cs+(1,) for j in range(1, degree//2+1) for cs in product(range(3), repeat=j)
                if cs[0]]
    for cs in product(range(3), repeat=degree):
        if cs[0] and not any(divides(cs+(1,), f) for f in divisors):
            return TernaryField(3, cs+(1,))
    raise ArithmeticError("no irreducible of the requested degree")


def expand_ternary(poly, value, field):
    """Substitute Y = value + X Y using odd-characteristic Hasse coefficients."""
    out = {}
    powers = field.powers_of(value, 1+max(b for _, b in poly))
    for (a, b), coeff in poly.items():
        for j in range(b+1):
            factor = comb(b, j) % 3
            if factor:
                key = a+j, j
                delta = field.mul(field.mul(coeff, powers[b-j]), factor)
                out[key] = field.add(out.get(key, 0), delta)
    return {key: v for key, v in out.items() if v}


def weighted_degree(cost, degree):
    def terms_at(w):
        j = w//degree
        return (j+1)*(w+1)-degree*j*(j+1)//2

    lo, hi = -1, cost
    while hi-lo > 1:
        mid = (hi+lo)//2
        if terms_at(mid) > cost:
            hi = mid
        else:
            lo = mid
    return hi


def interpolate(multiplicities, dimension, field):
    degree = max(1, dimension-1)
    cost = sum(r*(r+1)//2 for row in multiplicities for r in row.values())
    bound = weighted_degree(cost, degree)
    terms = [(a, b) for b in range(bound//degree+1) for a in range(bound-degree*b+1)]
    xp = [field.powers_of(x, bound+1) for x in range(field.order)]
    equations = []
    for x, row in enumerate(multiplicities):
        for y, r in row.items():
            for u in range(r):
                for v in range(r-u):
                    eq = []
                    for a, b in terms:
                        scalar = (comb(a, u)*comb(b, v)) % 3
                        entry = 0
                        if scalar:
                            entry = field.mul(scalar, field.mul(xp[x][a-u], xp[y][b-v]))
                        eq.append(entry)
                    equations.append(eq)
    reduced, pivots = field.reduce(equations, len(terms))
    pivot_set = set(pivots)
    free = next(j for j in range(len(terms)) if j not in pivot_set)
    vector = {terms[free]: 1}
    for row, j in zip(reduced, pivots):
        if row[free]:
            vector[terms[j]] = field.neg(row[free])
    return bound, vector


class MeasurementCode:
    def __init__(self, variables, field):
        if variables < 1:
            raise ValueError("a measured source needs a named bit")
        self.variables = variables
        self.field = field
        self.dimension = (variables+field.degree-1)//field.degree
        self.masks = []
        self.characters = [tuple(field.mul(c, a) % 3 for c in range(field.order))
                           for a in range(field.order)]
        for x in range(field.order):
            powers = field.powers_of(x, self.dimension)
            symbols = [field.mul(powers[i//field.degree], field.powers[i % field.degree])
                       for i in range(variables)]
            for c in range(field.order):
                self.masks.append(tuple(self.characters[a][c] for a in symbols))

    @classmethod
    def for_advantage(cls, variables, advantage):
        delta = Fraction(advantage)
        if not 0 < delta <= Fraction(2, 3):
            raise ValueError("expected a positive advantage over one third")
        e = 2
        while 3**e*delta**2 < 16*max(1, (variables+e-1)//e-1):
            e += 1
        return cls(variables, ternary_field(e))

    def multiplicities(self, word):
        q = self.field.order
        if len(word) != q*q or any(v not in (0, 1, 2) for v in word):
            raise ValueError("a full ternary batch is required")
        rows = []
        for x in range(q):
            received = word[x*q:(x+1)*q]
            row = {}
            for a, character in enumerate(self.characters):
                agreements = Counter((v-z) % 3 for v, z in zip(received, character))
                score = 3*max(agreements.values())-q
                if score > 0:
                    row[a] = score
            rows.append(row)
        return rows

    def candidate_words(self, rows):
        _, poly = interpolate(rows, self.dimension, self.field)
        roots = polynomial_roots(poly, self.dimension, self.field, expand_ternary)
        for coeffs in sorted(roots):
            digits = tuple(v for a in coeffs for v in self.field.digits(a))
            if all(v <= 1 for v in digits[:self.variables]) and not any(digits[self.variables:]):
                yield digits[:self.variables]


class AffineBatch:
    """Pad the query masks and offsets with independent low-degree field polynomials."""
    def __init__(self, code, locality, rng):
        if type(locality) is not int or locality < 1:
            raise ValueError("locality must be a positive integer")
        self.code = code
        size = len(code.masks)
        self.locality = min(locality, size)
        self.pad_field = ternary_field(2*code.field.degree) if self.locality > 1 else None
        constants = tuple(rng.randrange(3) for _ in range(code.variables+1))
        coeffs = [tuple(rng.randrange(size) for _ in range(self.locality-1)) for _ in constants]
        self.masks, self.offsets = [], []
        for i, row in enumerate(code.masks):
            values = [(c+self.pad_value(cs, i)) % 3 for c, cs in zip(constants, coeffs)]
            self.masks.append(tuple((r+v) % 3 for r, v in zip(row, values)))
            self.offsets.append(values[-1])

    def pad_value(self, coeffs, address):
        if not coeffs:
            return 0
        field = self.pad_field
        return field.mul(address, field.evaluate(coeffs, address)) % 3

    def iid_groups(self, capacity):
        """Minimum partition into groups of independent padding evaluations of bounded size."""
        if type(capacity) is not int or capacity < 1:
            raise ValueError("a device must have at least one input position")
        size = len(self.masks)
        if self.locality == 1 or capacity == 1:
            return [(z,) for z in range(size)]
        field = self.pad_field
        rows = [(1, *(field.mul(p, basis) % 3
                      for p in field.powers_of(z, self.locality)[1:] for basis in field.powers))
                for z in range(size)]
        width = len(rows[0])
        rank = min(capacity, len(echelon(rows, width, 3)[1]))
        # Translation transitivity attains the whole-set density bound in matroid partition.
        classes = [set() for _ in range((size+rank-1)//rank)]
        def independent(indices):
            if len(indices) > rank:
                return False
            return len(echelon([rows[i] for i in indices], width, 3)[1]) == len(indices)

        for root in range(size):
            # A shortest exchange path inserts the new address, moving one old address per arc.
            queue, parent = [root], {root: None}
            for x in queue:
                destination = next((j for j, group in enumerate(classes)
                                    if x not in group and independent(group | {x})), None)
                if destination is not None:
                    classes[destination].add(x)
                    while parent[x] is not None:
                        previous, j = parent[x]
                        classes[j].remove(x)
                        classes[j].add(previous)
                        x = previous
                    break
                for j, group in enumerate(classes):
                    if x in group:
                        continue
                    for y in sorted(group):
                        if y not in parent and independent((group-{y}) | {x}):
                            parent[y] = (x, j)
                            queue.append(y)
            else:
                raise ArithmeticError("the translated bases did not cover the padding rows")
        return [tuple(sorted(group)) for group in classes]

    def decode(self, digits, advantage, verify):
        if len(digits) != len(self.masks) or any(v not in (0, 1, 2) for v in digits):
            raise ValueError("expected one reply per scheduled record")
        delta = Fraction(advantage)
        if not 0 < delta <= Fraction(2, 3):
            raise ValueError("expected a positive advantage over one third")
        unmasked = tuple((v-b) % 3 for v, b in zip(digits, self.offsets))
        size = len(unmasked)
        # Small integral multiplicities often certify a word before full interpolation.
        # Each trial and the fallback use only the already received numerical batch.
        for full in (False, True):
            for coeffs in product(range(size), repeat=self.locality-1):
                word = tuple((v-self.pad_value(coeffs, i)) % 3 for i, v in enumerate(unmasked))
                rows = self.code.multiplicities(word)
                divisor = reduce(gcd, (r for row in rows for r in row.values()), 0)
                if not divisor or (full and divisor == 1):
                    continue
                if divisor > 1:
                    reduced = [{a: r//divisor for a, r in row.items()} for row in rows]
                    if full:
                        cost = sum(r*(r+1)//2 for row in reduced for r in row.values())
                        bound = weighted_degree(cost, max(1, self.code.dimension-1))
                        if 2*divisor*bound < 3*delta*size:
                            continue
                    else:
                        rows = reduced
                for candidate in self.code.candidate_words(rows):
                    if verify(candidate):
                        return candidate
        return None

    def native(self, isolated, gap_compiler, joint_estimate, decorated, verify, advantage,
               record=printed_record):
        layouts = [residue_print(isolated, row, offset, gap_compiler)
                   for row, offset in zip(self.masks, self.offsets)]
        reports = tuple(joint_estimate(tuple(record(w, decorated) for w in layouts)))
        digits = tuple(w.symbol(v, decorated) for w, v in zip(layouts, reports, strict=True))
        return self.decode(digits, advantage, verify)


def iid_list_round(batch, isolated, gap_compiler, joint_lists, decorated, verify, advantage, rng,
                   *, group_size, vector_width=1, list_limit=1, record=printed_record):
    """Place code measurements at private random positions of entirely iid device invocations.

    Each invocation receives group_size groups, each of vector_width numerical records.
    Its output supplies one list of candidate numerical vectors per group.
    """
    if (type(group_size) is not int or type(vector_width) is not int or type(list_limit) is not int
            or min(group_size, vector_width, list_limit) < 1 or list_limit >= 3**vector_width):
        raise ValueError("expected positive group and vector sizes and a proper numerical list limit")
    if not 0 < advantage <= 1-Fraction(list_limit, 3**vector_width):
        raise ValueError("invalid advantage above the random numerical list")
    scheduled = []
    for indices in batch.iid_groups(group_size):
        private = dict(zip(rng.sample(range(group_size), len(indices)), indices))
        block, inputs = [], []
        for j in range(group_size):
            idx = private.get(j)
            target = (tuple(rng.randrange(3) for _ in range(batch.code.variables))
                      if idx is None else batch.masks[idx])
            a = digits(rng.randrange(1, 3**vector_width), vector_width)
            matrix = conditional_matrix(target, a, rng)
            offsets = tuple(rng.randrange(3) for _ in matrix)
            layouts = tuple(residue_print(isolated, r, b, gap_compiler) for r, b in zip(matrix, offsets))
            block.append((idx, a, offsets, layouts, rng.randrange(list_limit)))
            inputs.append(tuple(record(w, decorated) for w in layouts))
        scheduled.append((block, tuple(inputs)))

    projected = [0]*len(batch.masks)
    for block, inputs in scheduled:
        replies = joint_lists(inputs)
        for (idx, a, offsets, layouts, pick), options in zip(block, replies, strict=True):
            if len(options) > list_limit:
                raise ValueError("a returned list exceeds its declared bound")
            if idx is None:
                continue
            point = (0,)*vector_width
            if pick < len(options):
                point = tuple(w.symbol(v, decorated) for w, v in zip(layouts, options[pick], strict=True))
            projected[idx] = (dot(a, point)-dot(a, offsets)+batch.offsets[idx]) % 3
    alphabet = 3**vector_width
    delta = 2*alphabet*Fraction(advantage)/(3*list_limit*(alphabet-1))
    return batch.decode(projected, delta, verify)


def isolated_native_attempt(clauses, variables, advantage, locality, gap_compiler, joint_estimate,
                            decorated, rng, *, code=None, record=printed_record):
    """Make one random isolation and one nonadaptive call; verify any candidate on the old clauses."""
    rows, _ = proper_rows(clauses, variables)
    count = rng.randrange(1, variables+2)
    restricted = isolated_formula(rows, variables, [rng.getrandbits(variables) for _ in range(count)],
                                  [rng.randrange(2) for _ in range(count)])
    if code is None:
        code = MeasurementCode.for_advantage(variables, advantage)
    if code.variables != variables:
        raise ValueError("field code and source disagree on the number of named bits")

    def verify(word):
        return all(any(word[abs(v)-1] == (v > 0) for v in row) for row in rows)

    return AffineBatch(code, locality, rng).native(
        restricted, gap_compiler, joint_estimate, decorated, verify, advantage, record)
