"""Sum and sample a printed binary packet cycle with private unary evidence."""

from fractions import Fraction
from itertools import product
from math import prod

from counted_boundaries_on_a_private_clause_cycle import BITS, IDENTITY, matrix_product
from passive_packet_perfect_sample import weighted_index
from planar_cold_clause_partition import COLD


def _fields(supplied, names):
    fields = {}
    for name, pair in (supplied or {}).items():
        if type(name) is not int or name not in names:
            raise ValueError("evidence must use a printed private variable of the indicated kind")
        pair = tuple(pair)
        if len(pair) != 2 or any(isinstance(value, float) for value in pair):
            raise ValueError("supply two exact rational likelihoods per private bit")
        zero, one = map(Fraction, pair)
        if min(zero, one) < 0 or zero + one == 0:
            raise ValueError("likelihoods must be nonnegative with at least one positive entry")
        fields[name] = zero, one
    return fields


class EvidencedPrivateCycle:
    """Full native matrices by retained difference, and the matching conditional lift."""

    def __init__(self, law, state_fields=None, helper_fields=None):
        self.law = law
        self.variables = tuple(f.packet.left for f in law.transfers)
        self.state_fields = _fields(state_fields, set(self.variables))
        helpers = {v for f in law.transfers for v in f.packet.helpers}
        self.helper_fields = _fields(helper_fields, helpers)
        self.resets = frozenset(i for i, v in enumerate(self.variables)
                                if 0 in self.state_fields.get(v, (1, 1)))
        self.tables = []
        self.helper_weights = []
        for transfer in law.transfers:
            packet = transfer.packet
            state_field = self.state_fields.get(packet.left, (1, 1))
            factors = [prod(self.helper_fields.get(v, (1, 1))[bit]
                            for v, bit in zip(packet.helpers, word))
                       for word in transfer.helper_words]
            weights = {key: tuple(factor * COLD**loss for factor, loss in zip(factors, losses))
                       for key, losses in transfer.costs.items()}
            self.helper_weights.append(weights)
            matrices = {(a, b): tuple(state_field[h] * sum(weights[a, b, h, j])
                                      for h, j in product(BITS, repeat=2))
                        for a, b in product(BITS, repeat=2)}
            if any(matrices[a, b] != matrices[0, a ^ b] for a, b in matrices):
                raise ValueError("weighted native transfers must depend only on the retained difference")
            self.tables.append((matrices[0, 0], matrices[0, 1]))

    def complete(self, core_word, rng):
        """Draw the private states and their actual helper fillings given the core."""
        edges = [tuple(core_word[v] for v in f.packet.edge) for f in self.law.transfers]
        matrices = [table[a ^ b] for table, (a, b) in zip(self.tables, edges)]
        length = len(matrices)
        suffix = [IDENTITY] * (length + 1)
        for i in reversed(range(length)):
            suffix[i] = matrix_product(matrices[i], suffix[i+1])
        start = weighted_index([suffix[0][0], suffix[0][3]], rng)
        word = dict(core_word)
        h = start
        for i, transfer in enumerate(self.law.transfers):
            a, b = edges[i]
            right_weights = [matrices[i][2*h+j] * suffix[i+1][2*j+start] for j in BITS]
            j = weighted_index(right_weights, rng)
            helper = weighted_index(self.helper_weights[i][a, b, h, j], rng)
            word[transfer.packet.left] = h
            word.update(zip(transfer.packet.helpers, transfer.helper_words[helper]))
            h = j
        return word
