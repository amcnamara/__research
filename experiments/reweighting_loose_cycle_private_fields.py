"""Sample a complete reference private word weighted by the reciprocal of its open-cover return."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache, reduce
from itertools import product

from microscopic_output_from_signed_row_queries import native_packet, private_fields
from passive_packet_perfect_sample import weighted_index
from signed_row_covers_on_a_loose_clause_cycle import LooseCover, add, amplitude_squares, eye, mul, trace, zeros
from tilted_face_covers_on_a_loose_cycle import field_matrices, open_counts


def distribution_product(polynomials):
    values = [1]
    for row in polynomials:
        after = [0]*(len(values)+len(row)-1)
        for i, x in enumerate(values):
            for j, y in enumerate(row):
                after[i+j] += x*y
        values = after
    return values


@cache
def open_block(decorated, twists):
    by_label = defaultdict(dict)
    total = {}
    for forced in product(range(4), repeat=len(twists)):
        label = open_counts(forced) + (0,)*(4-len(twists))
        matrices = [field_matrices(decorated, t)[h] for t, h in zip(twists, forced)]
        weight = reduce(mul, matrices)
        by_label[label][forced] = weight
        total[label] = add(total.get(label, zeros(3)), weight)
    return total, by_label


def choose(options, weights, rng):
    return options[weighted_index(weights, rng)]


@cache
def private_classes(decorated):
    packet = native_packet(decorated)
    groups = defaultdict(list)
    for z, weights in enumerate(packet.weights):
        groups[private_fields(z, decorated)].append((z, weights[7]))
    return {field: tuple(zip(*choices)) for field, choices in groups.items()}


@cache
def base_fields(decorated):
    return LooseCover(decorated).fields


@cache
def restricted_fields(decorated, twist, previous, outgoing, forced):
    rows = []
    for (u, v, w), base in base_fields(decorated).items():
        e, f = (u, previous) if twist else (u+previous, 0)
        if v == outgoing and int(e != f) + 2*int(w != 0) == forced:
            rows.append(((u, v, w), base * sum(amplitude_squares(4, e, f)) * sum(amplitude_squares(2, w, 0))))
    return tuple(zip(*rows))


def thermal_bit(e, f, rng):
    top = max(e, f)
    return weighted_index([1 << (256*(top-e)), 1 << (256*(top-f))], rng)


def remove_one(signature, label):
    i = signature.index(label)
    return signature[:i] + signature[i+1:]


class TypeWeightedReference:
    """Exact rational transfer over the multiplicities of at most 48 four-row polynomials."""

    def __init__(self, decorated, twists, cap):
        self.decorated = decorated
        self.twists = tuple(twists)
        self.cap = cap
        self.blocks = [self.twists[i:i+4] for i in range(0, len(twists), 4)]
        self.suffix = [{(): eye(3)}]
        for block in reversed(self.blocks):
            previous = {}
            totals, _ = open_block(decorated, block)
            for label, step in totals.items():
                for tail, rest in self.suffix[-1].items():
                    key = tuple(sorted((label,) + tail))
                    mass = mul(step, rest)
                    previous[key] = add(previous[key], mass) if key in previous else mass
            self.suffix.append(previous)
        self.suffix.reverse()
        self.root = []
        self.weights = []
        ordinary_mass = 0
        for signature, weight in self.suffix[0].items():
            counts = distribution_product(signature)
            inverse = F(sum(counts), sum(counts[:cap+1]))
            ordinary_mass += trace(weight)
            for seam in range(3):
                if weight[seam][seam]:
                    self.root.append((signature, seam))
                    self.weights.append(inverse*weight[seam][seam])
        self.domination = sum(self.weights)/ordinary_mass

    def _field_path(self, rng):
        signature, seam = choose(self.root, self.weights, rng)
        previous = seam
        fields = []
        for i, block in enumerate(self.blocks):
            totals, choices = open_block(self.decorated, block)
            options, weights = [], []
            for label in sorted(set(signature) & totals.keys()):
                remainder = remove_one(signature, label)
                tail = self.suffix[i+1].get(remainder)
                if tail is None:
                    continue
                for end in range(3):
                    mass = totals[label][previous][end] * tail[end][seam]
                    if mass:
                        options.append((label, end, remainder))
                        weights.append(mass)
            label, end, signature = choose(options, weights, rng)
            patterns = choices[label]
            forced = choose(tuple(patterns), [m[previous][end] for m in patterns.values()], rng)
            matrices = [field_matrices(self.decorated, t)[h] for t, h in zip(block, forced)]
            suffix = [eye(3)]
            for step in reversed(matrices):
                suffix.append(mul(step, suffix[-1]))
            suffix.reverse()
            for j, (twist, h) in enumerate(zip(block, forced)):
                outgoing = weighted_index([matrices[j][previous][v]*suffix[j+1][v][end]
                                           for v in range(3)], rng)
                table = restricted_fields(self.decorated, twist, previous, outgoing, h)
                fields.append(choose(*table, rng))
                previous = outgoing
            assert previous == end
        assert previous == seam and not signature
        return fields

    def draw(self, rng):
        fields = self._field_path(rng)
        private = []
        xs = ys = 0
        classes = private_classes(self.decorated)
        for i, (u, v, w) in enumerate(fields):
            previous = fields[i-1][1]
            e, f = (u, previous) if self.twists[i] else (u+previous, 0)
            xs |= thermal_bit(e, f, rng) << i
            ys |= thermal_bit(w, 0, rng) << i
            private.append(choose(*classes[u, v, w], rng))
        return xs, ys, tuple(private)
