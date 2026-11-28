"""Exact native law and translation-equivariant circuits on an even alternating OR cycle."""

from fractions import Fraction
from random import SystemRandom

from check_sat_loss_at_five_row_junctions import print_native
from parity_scores_at_five_row_junctions import COLD, thermal_table
from winding_at_signed_five_row_junctions import complete_source_word


def cycle_clauses(k):
    if k < 4 or k % 2:
        raise ValueError("the source needs an even cycle of at least four heads")
    copies = (k - 1).bit_length()
    clauses = []
    for edge in range(k):
        left, right = edge + 1, (edge + 1) % k + 1
        for pad_index in range(copies):
            pad = k + edge * copies + pad_index + 1
            for head_sign in (1, -1):
                for pad_sign in (1, -1):
                    clauses.append((head_sign * left, head_sign * right, pad_sign * pad))
    return tuple(clauses)


def wall_count(heads):
    return sum(heads[i - 1] == bit for i, bit in enumerate(heads))


class AlternatingHeadCycle:
    def __init__(self, k, decorated=False, t=COLD):
        self.clauses = cycle_clauses(k)
        self.k = k
        self.copies = (k - 1).bit_length()
        self.decorated = decorated
        self.t = Fraction(t)
        if not 0 < self.t <= 1:
            raise ValueError("expected a positive penalty weight at most one")
        h0, h1, h2, h3 = thermal_table(decorated, self.t)
        self.opposite_pad_weight = (h1 * h2) ** 2
        self.wall_odds = (h0 * h3 / (h1 * h2)) ** self.copies
        self.head_sum = (1 + self.wall_odds) ** k + (1 - self.wall_odds) ** k

    def head_probability(self, heads):
        if len(heads) != self.k or any(bit not in (0, 1) for bit in heads):
            raise ValueError("expected one bit per head")
        return self.wall_odds ** wall_count(heads) / self.head_sum

    def partition(self):
        pads = self.k * self.copies
        return (1 << (pads + len(self.clauses) + 1)) * self.opposite_pad_weight ** pads * self.head_sum

    def sample_heads(self, rng):
        numerator = self.wall_odds.numerator
        total = numerator + self.wall_odds.denominator
        while True:
            walls = [rng.randrange(total) < numerator for _ in range(self.k)]
            if sum(walls) % 2 == 0:
                break
        heads = [rng.randrange(2)]
        for wall in walls[:-1]:
            heads.append(heads[-1] ^ (1 - wall))
        return tuple(heads)

    def complete(self, heads, rng):
        if len(heads) != self.k or any(bit not in (0, 1) for bit in heads):
            raise ValueError("expected one bit per head")
        sources = dict(enumerate(heads, start=1))
        for offset in range(self.k * self.copies):
            sources[self.k + offset + 1] = rng.randrange(2)
        return complete_source_word(self.clauses, self.decorated, self.t, sources, rng)

    def sample_exact(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        return self.complete(self.sample_heads(rng), rng)

    def probability(self, word):
        _, last, blocks = print_native(self.clauses, self.decorated)
        if set(word) != set(range(1, last + 1)) or any(bit not in (0, 1) for bit in word.values()):
            raise ValueError("expected the complete printed Boolean word")
        failed = sum(not any(word[abs(v)] ^ (v < 0) for v in row)
                     for block in blocks for row in block)
        return self.t ** failed / self.partition()


def uniform_pulse_word(clauses, decorated, source, movers):
    """Prepared basis support of the two uniform cost pulses; mover i is the first path bit on edge i."""
    k = len(movers)
    if tuple(clauses) != cycle_clauses(k):
        raise ValueError("the pulse uses the standard edge and pad order")
    copies = (k - 1).bit_length()
    anchor = k * (copies + 1) + 1
    if not 0 <= source < 1 << (anchor - 1) or any(value not in (0, 1) for value in movers):
        raise ValueError("invalid source or path bits")
    word = source
    cursor = anchor
    for block in range(len(clauses)):
        active = block % (4 * copies) == 0
        for port in range(3):
            value = movers[block // (4 * copies)] if active and port == 0 else 0
            word |= (value | 6) << cursor  # path value, right bit one, helper one
            cursor += 3
            if decorated:
                word |= 1 << cursor
                cursor += 1
        cursor += 1  # each closing pad is zero
    return word


def circulating_registers(marks, values, differences):
    """Basis action of the linear-depth circuit, indexed by the edge leaving each head."""
    k = len(marks)
    if (k < 4 or k % 2 or len(values) != k or len(differences) != k
            or any(bit not in (0, 1) for register in (marks, values, differences) for bit in register)):
        raise ValueError("expected three Boolean registers on the same even cycle")
    marks, values = tuple(marks), tuple(values)
    output = [0] * k
    for _ in range(k):
        for i in range(k):
            output[i] ^= marks[i] & values[i]
        values = tuple(value ^ change for value, change in zip(values, differences))
        marks = marks[-1:] + marks[:-1]
        values = values[-1:] + values[:-1]
    return tuple(output)


def circulating_native_gates(k):
    """Yield parallel one-site gates and native row pulses for all translates of each role.

    Role 0 is the head. Roles 1 through 4 are first path bits in the four
    signed clauses at pad zero on the outgoing edge, in printer order.
    A row instruction uses endpoint 0 (left) or 1 (right). Phase angles
    on one-site gates are integer multiples of pi/4.
    """
    if k < 4 or k % 2:
        raise ValueError("the circuit needs an even cycle of at least four heads")
    head, mark, value, change, output = range(5)

    def cnot(leaf, port, to_head):
        target = head if to_head else leaf
        yield ("H", target)
        yield ("row", leaf, port)
        if leaf in (1, 2):  # the two positive-head source clauses
            yield ("phase", leaf, 4)
        yield ("H", target)

    def swap(leaf, port):
        yield from cnot(leaf, port, True)
        yield from cnot(leaf, port, False)
        yield from cnot(leaf, port, True)

    for _ in range(k):
        yield ("H", output)
        for leaf in (mark, value, output):
            yield ("phase", leaf, 1)
        for subset in ((mark, value), (mark, output), (value, output), (mark, value, output)):
            for leaf in subset:
                yield from cnot(leaf, 0, True)
            yield ("phase", head, 1 if len(subset) == 3 else -1)
            for leaf in reversed(subset):
                yield from cnot(leaf, 0, True)
        yield ("H", output)
        yield from cnot(change, 0, True)
        yield from cnot(value, 0, False)
        yield from cnot(change, 0, True)
        for leaf in (mark, value):
            yield from swap(leaf, 1)
            yield from swap(leaf, 0)
    yield from swap(output, 0)
