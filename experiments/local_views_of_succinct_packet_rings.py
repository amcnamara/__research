"""Compute exact probabilities of finitely many named Gibbs bits on a succinct ring."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from succinct_signed_packets_for_circuit_acceptance import block_weights, factors


@cache
def private_energies(mode, truth, anchor):
    root, last, blocks = print_native([(1, 2, 3)], mode == "decorated")
    masks = literal_masks(blocks[0])
    prefix = truth | (anchor << (root - 1))
    return bytes(loss(masks, prefix | (bits << root)) for bits in range(1 << (last - root)))


@cache
def pinned_private_mass(mode, truth, anchor, mask, value, activity):
    energies = private_energies(mode, truth, anchor)
    if mask == len(energies) - 1:
        return activity ** energies[value]
    counts = Counter(energy for bits, energy in enumerate(energies) if bits & mask == value)
    return sum(count * activity**energy for energy, count in counts.items())


def multiply(left, right):
    return [[sum(left[i][k] * right[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


class LocalGibbs:
    def __init__(self, ring, mode, activity):
        if mode not in ("raw", "bare", "decorated") or not 0 < activity <= 1:
            raise ValueError("Expected a packet mode and a positive activity at most one")
        self.ring = ring
        self.mode = mode
        self.activity = Fraction(activity)
        self.private = {"raw": 0, "bare": 10, "decorated": 13}[mode]
        self.total = ring.sites + int(bool(self.private)) + self.private * ring.rows
        self.weights = block_weights(mode, self.activity)
        _, ratio = factors(self.weights)
        self.data = {
            True: (Fraction(1, 8),) * 8,
            False: tuple(self.weights[z ^ 1] / (8 * ratio * self.weights[z]) for z in range(8)),
        }

    def evidence(self, pins):
        """Return the exact joint probability of a dictionary of one-based physical site pins."""
        old = defaultdict(dict)
        blocks = defaultdict(dict)
        root = self.ring.sites + 1
        for site, bit in pins.items():
            if not 1 <= site <= self.total or bit not in (0, 1):
                raise ValueError("Invalid physical site or bit")
            if site < root:
                cell, port = divmod(site - 1, 4)
                old[cell][port] = bit
            elif site > root:
                home, position = divmod(site - root - 1, self.private)
                cell, slot = divmod(home, 16)
                mask, value = blocks[cell].get(slot, (0, 0))
                blocks[cell][slot] = mask | (1 << position), value | (bit << position)

        size = self.ring.cells
        edges = {cell for cell, slots in blocks.items() if any(slot >= 8 for slot in slots)}
        nodes = set(old) | set(blocks) | {(i + 1) % size for i in edges}
        starts = [i for i in nodes if (i - 1) % size not in edges]
        anchors = (0, 1) if self.private else (0,)
        probability = Fraction()
        for anchor in anchors:
            if self.private and root in pins and anchor != pins[root]:
                continue
            matrices = {}
            for cell in nodes:
                active = self.ring.active(cell)
                matrix = [[Fraction(), Fraction()] for _ in range(2)]
                for u, v, w, e, successor in product(range(2), repeat=5):
                    word = (u, v, w, e)
                    if any(word[port] != bit for port, bit in old[cell].items()):
                        continue
                    data = u | (v << 1) | (w << 2)
                    bridge = u | (successor << 1) | (e << 2)
                    weight = self.data[active][data] / 2
                    for slot, (mask, value) in blocks[cell].items():
                        if slot < 8:
                            truth = data ^ (1 if slot == 0 and not active else slot)
                        else:
                            truth = bridge ^ (slot - 8)
                        mass = pinned_private_mass(self.mode, truth, anchor, mask, value, self.activity)
                        weight *= mass / self.weights[truth]
                    matrix[u][successor] += weight
                matrices[cell] = matrix

            if len(edges) == size:
                transfer = [[1, 0], [0, 1]]
                for cell in range(size):
                    transfer = multiply(transfer, matrices[cell])
                value = transfer[0][0] + transfer[1][1]
            else:
                value = Fraction(1)
                for cell in starts:
                    transfer = matrices[cell]
                    while cell in edges:
                        cell = (cell + 1) % size
                        transfer = multiply(transfer, matrices[cell])
                    # The last column index is a dummy because the final outgoing edge is absent.
                    value *= transfer[0][0] + transfer[1][0]
            probability += value / len(anchors)
        return probability


class LazyWord:
    """One consistent sampled word, exposed one physical site at a time."""

    def __init__(self, law, rng):
        self.law = law
        self.rng = rng
        self.pins = {}
        self.mass = Fraction(1)

    def bit(self, site):
        if site not in self.pins:
            with_one = self.law.evidence({**self.pins, site: 1})
            chance = with_one / self.mass
            bit = int(self.rng.randrange(chance.denominator) < chance.numerator)
            self.pins[site] = bit
            self.mass = with_one if bit else self.mass - with_one
        return self.pins[site]


def half_power_test(weights, triples):
    """Give the rational acceptance probability after observing the data triples."""
    likelihood = prod(weights[z ^ 1] / weights[z] for z in triples)
    if likelihood == 1:
        return Fraction(1, 2)
    return Fraction(likelihood < 1)


def sufficient_copies(ratio, seed_bits, margin=4):
    """Find the first d with R**d >= 2**(seed_bits+margin), using exact integers."""
    if ratio <= 1 or seed_bits < 0 or margin < 0:
        raise ValueError("Expected a nonconstant likelihood and a nonnegative target")
    target = 1 << (seed_bits + margin)
    lower, upper = 0, 1
    while ratio**upper < target:
        upper *= 2
    while lower < upper:
        middle = (lower + upper) // 2
        if ratio**middle < target:
            lower = middle + 1
        else:
            upper = middle
    return lower
