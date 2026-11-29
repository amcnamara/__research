"""Hard row-degree projections of joint field/raw empirical types on the native OR packets."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import comb, prod

from microscopic_output_from_signed_row_queries import ProjectedRows, native_packet, private_fields, signs


def multinomial(counts):
    total = 0
    ways = 1
    for count in counts:
        if type(count) is not int or count < 0:
            raise ValueError("counts must be nonnegative integers")
        ways *= comb(total + count, count)
        total += count
    return ways


@cache
def mask_polynomial(raw_counts):
    """Coefficient by mask multiplicity in the signed generating polynomial of a named raw word."""
    alphabet = len(raw_counts)
    if alphabet < 2 or alphabet & (alphabet - 1):
        raise ValueError("the raw alphabet must be a power of two")
    multinomial(raw_counts)
    polynomial = {(0,) * alphabet: 1}
    for y, count in enumerate(raw_counts):
        for _ in range(count):
            following = defaultdict(int)
            for exponents, coefficient in polynomial.items():
                for mask in range(alphabet):
                    updated = list(exponents)
                    updated[mask] += 1
                    following[tuple(updated)] += signs(mask, y) * coefficient
            polynomial = {key: value for key, value in following.items() if value}
    return polynomial


class TypeProjection:
    """Integer synthesis weights and exact atom scores of a normalized projected type vector."""

    def __init__(self, rows, cap):
        self.rows = tuple(tuple(row) for row in rows)
        if not self.rows or any(len(row) != len(self.rows[0]) for row in self.rows):
            raise ValueError("supply counts on one common alphabet for each field")
        self.alphabet = len(self.rows[0])
        self.size = sum(map(sum, self.rows))
        if type(cap) is not int or not 0 <= cap <= self.size:
            raise ValueError("the query cap must be between zero and the total row count")
        self.cap = cap
        self.groups = []
        self.degree_weights = []
        for row in self.rows:
            multiplicity = multinomial(row)
            group = {}
            weighted = [0] * (cap + 1)
            for masks, coefficient in mask_polynomial(row).items():
                degree = sum(row) - masks[0]
                if degree > cap:
                    continue
                ways = multinomial(masks)
                value, remainder = divmod(multiplicity * coefficient, ways)
                if remainder:
                    raise ArithmeticError("the named mask Fourier sum must be integral")
                group[masks] = (degree, ways, value)
                weighted[degree] += ways * value**2
            self.groups.append(group)
            self.degree_weights.append(weighted)
        self.suffix = [[1] * (cap + 1)]
        for weighted in reversed(self.degree_weights):
            following = self.suffix[-1]
            self.suffix.append([sum(weighted[j] * following[h-j] for j in range(h+1))
                                for h in range(cap+1)])
        self.suffix.reverse()
        self.norm = self.suffix[0][cap]
        self.return_mass = Fraction(self.norm, self.alphabet**self.size *
                                    prod(map(multinomial, self.rows)))

    def rotation_weights(self, field, budget):
        """Mask types and squared rotation weights, before distributing masks over named sites."""
        if not 0 <= field < len(self.groups) or not 0 <= budget <= self.cap:
            raise ValueError("invalid field or budget")
        following = self.suffix[field+1]
        return {counts: ways * value**2 * following[budget-degree]
                for counts, (degree, ways, value) in self.groups[field].items()
                if degree <= budget}

    def probability(self, output_rows):
        """One named atom conditional on the field word, measured in target-relative coordinates."""
        output_rows = tuple(tuple(row) for row in output_rows)
        if (len(output_rows) != len(self.rows) or
                any(len(row) != self.alphabet or sum(row) != sum(target)
                    for row, target in zip(output_rows, self.rows))):
            raise ValueError("output counts must agree with the named field multiplicities")
        amplitudes = [1] + [0] * self.cap
        for group, row in zip(self.groups, output_rows):
            polynomial = mask_polynomial(row)
            local = [0] * (self.cap+1)
            for masks, (degree, _, value) in group.items():
                local[degree] += polynomial.get(masks, 0) * value
            amplitudes = [sum(local[j] * amplitudes[h-j] for j in range(h+1))
                          for h in range(self.cap+1)]
        return Fraction(sum(amplitudes)**2, self.alphabet**self.size * self.norm)


def reserve_chart(count, rng):
    """Uniform joint type on all 27 fields and eight raw values, followed by its named field word."""
    if type(count) is not int or count < 1:
        raise ValueError("use a positive number of clauses")
    slots = 27 * 8
    cuts = [-1] + sorted(rng.sample(range(count+slots-1), slots-1)) + [count+slots-1]
    counts = [b-a-1 for a, b in zip(cuts, cuts[1:])]
    rows = tuple(tuple(counts[i:i+8]) for i in range(0, slots, 8))
    fields = [z for z, row in enumerate(rows) for _ in range(sum(row))]
    rng.shuffle(fields)
    return rows, fields


@cache
def private_fillings(decorated):
    """Integer masses for the sign-free completion of a named ternary field, at anchor zero."""
    groups = defaultdict(list)
    for private, row in enumerate(native_packet(decorated).weights):
        z = private_fields(private, decorated)
        groups[9*z[0] + 3*z[1] + z[2]].append((private, row[7]))
    return dict(groups)


def draw_private(field, decorated, rng):
    values = private_fillings(decorated)[field]
    ticket = rng.randrange(sum(weight for _, weight in values))
    for private, weight in values:
        if ticket < weight:
            return private
        ticket -= weight
    raise ArithmeticError("invalid conditional mass")


def weak_counts(total, slots):
    if slots == 1:
        yield (total,)
        return
    for count in range(total+1):
        for later in weak_counts(total-count, slots-1):
            yield (count, *later)


def joint_type_prices(packet, labels, count, cap):
    """Exact target, main and uniform-reserve shell masses for selecting the mixing probability.

    The micro-labels grouped together must have the same conditional raw law.
    """
    if len(labels) != len(packet.weights) or set(labels) != set(range(max(labels)+1)):
        raise ValueError("supply contiguous field indices for all microscopic names")
    fields = max(labels)+1
    representatives = [labels.index(z) for z in range(fields)]
    weights = [[0]*8 for _ in range(fields)]
    for z, private_row in zip(labels, packet.weights):
        reference = packet.weights[representatives[z]]
        if not reference[7] or any(a * reference[7] != b * private_row[7]
                                   for a, b in zip(private_row, reference)):
            raise ValueError("the private completion would depend on the raw coordinate")
        for y in range(8):
            weights[z][y] += private_row[y]
    preparation = ProjectedRows(packet, count, cap)
    shells = defaultdict(list)
    for counts in weak_counts(count, 8*fields):
        rows = tuple(tuple(counts[i:i+8]) for i in range(0, len(counts), 8))
        shells[tuple(map(sum, rows))].append(rows)
    classes = comb(count+8*fields-1, 8*fields-1)
    prices = []
    for field_counts, members in shells.items():
        charts = [TypeProjection(rows, cap) for rows in members]
        field_ways = multinomial(field_counts)
        scale = prod(Fraction(weights[z][7], packet.weights[representatives[z]][7])**m
                     for z, m in enumerate(field_counts))
        for rows in members:
            ways = field_ways * prod(map(multinomial, rows))
            target = Fraction(ways * prod(w**k for ws, ks in zip(weights, rows)
                                          for w, k in zip(ws, ks)), packet.total**count)
            raw = [y for row in rows for y, k in enumerate(row) for _ in range(k)]
            private = [p for p, m in zip(representatives, field_counts) for _ in range(m)]
            main = ways * scale * preparation.probability(raw, private, (0,)*count)
            reserve = sum(chart.probability(rows) for chart in charts) * Fraction(ways, classes*field_ways)
            prices.append((target, main, reserve))
    return prices


def moment(prices, reserve_weight):
    return sum(target**2 / ((1-reserve_weight)*main + reserve_weight*reserve)
               for target, main, reserve in prices)
