"""Complete and literally score all sixteen self-dual readouts of three exterior words."""

from collections import Counter
from dataclasses import dataclass

from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from three_nearest_evaluations_on_numbered_sat_banks import numbered_slot_words


ALL = (1 << 16) - 1


def table_value(table, address):
    """Bits 0 through 3 are the four values with the third input equal to zero."""
    if address >= 4:
        return 1 ^ ((table >> (7 - address)) & 1)
    return (table >> address) & 1


READOUTS = tuple(sum(table_value(table, addr) << table for table in range(16))
                 for addr in range(8))


def costs_by_table(failure_masks):
    distinct = Counter(failure_masks)
    return tuple(sum(count for mask, count in distinct.items() if mask >> table & 1)
                 for table in range(16))


@dataclass
class NativeReadouts:
    bits: dict
    scores: tuple

    def word(self, table):
        return {site: (pack >> table) & 1 for site, pack in self.bits.items()}

    def pair(self, table):
        return tuple((self.word(i), self.scores[i]) for i in (table, 15 ^ table))

    def best_table(self):
        def key(i):
            first, second = self.scores[i], self.scores[15 ^ i]
            return max(first, second), first + second, i

        return min(range(16), key=key)


def complete_readouts(printed, record, decorated, singles):
    """A bit slice per truth table, including each actual pivot and private register."""
    if len(singles) != 3:
        raise ValueError("three exterior words are required")
    exterior = {abs(lit) for row in record.rows for lit in row[1:]}
    bits = {v: READOUTS[sum(singles[j][v] << j for j in range(3))] for v in exterior}

    def satisfied(literal):
        return bits[abs(literal)] ^ (ALL if literal < 0 else 0)

    for j, star in enumerate(record.stars):
        banks = ([], [])
        for p, a, b in record.rows[30*j:30*(j+1)]:
            if abs(p) != star.pivot:
                raise ValueError("numbered row is outside its pivot star")
            banks[p < 0].append(ALL ^ (satisfied(a) | satisfied(b)))
        if tuple(map(len, banks)) != (15, 15):
            raise ValueError("expected fifteen rows of each pivot sign")
        zero, one = map(costs_by_table, banks)
        bits[star.pivot] = sum((a > b) << table for table, (a, b)
                               in enumerate(zip(zero, one, strict=True)))

    anchor = max(bits) + 1
    cursor = anchor
    bits[anchor] = 0
    for row in record.rows:
        prefix = 0
        for literal in row:
            before = prefix
            prefix |= satisfied(literal)
            bits[cursor + 1] = prefix
            bits[cursor + 2] = bits[cursor + 3] = ALL
            cursor += 3
            if decorated:
                cursor += 1
                bits[cursor] = ALL ^ before
        cursor += 1
        bits[cursor] = 0
    if bits.keys() != {abs(literal) for row in printed for literal in row}:
        raise ValueError("the constructed words omit or add physical registers")

    # Every clause on either printer is a ternary clause on the original names.
    microscopic = costs_by_table(ALL ^ (satisfied(a) | satisfied(b) | satisfied(c))
                                 for a, b, c in printed)
    ordinary = costs_by_table(ALL ^ (satisfied(p) | satisfied(a) | satisfied(b))
                              for p, a, b in record.rows)
    if ordinary != microscopic:
        raise ArithmeticError("ordinary minima disagree with the printed private completion")
    return NativeReadouts(bits, microscopic)


def numbered_slot_readouts(printed):
    """Use only signed numbered clauses. Return the physical words at the public slot choice."""
    printed = tuple(tuple(clause) for clause in printed)
    slot = numbered_slot_words(printed)
    record, decorated = record_from_native(printed)
    singles = [pair[0][0] for pair in slot.readouts[:3]]
    return slot.length, complete_readouts(printed, record, decorated, singles)
