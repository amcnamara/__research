"""A reversible one-query masking control using two actual numbered parity packets."""

from coded_inputs_for_the_physical_gap import BalancedPacketPrint, connected_header, xor_packet


class MaskedParityPrint:
    def __init__(self, copies, switch_count, decorated):
        if type(copies) is not int or copies < 2 or type(switch_count) is not int or switch_count < 0:
            raise ValueError("at least two copies and a nonnegative switch count are required")
        self.printer = BalancedPacketPrint(
            connected_header((1, 2, 3)), (xor_packet(copies),) * 2, decorated
        )
        self.block_size = self.printer.baseline.block_size
        self.rows = self.printer.baseline.rows
        if switch_count > self.rows // self.block_size:
            raise ValueError("each switch needs its own private helper")
        self.switch_count = switch_count
        self.readouts = []
        base = self.printer.baseline
        for packet in range(2):
            other = self.printer.tables[packet, 1]
            start, end = self.printer.gate_starts[packet:packet + 2]
            gate = next(i for i in range(start, end) if base.invert[i] != other.invert[i])
            index = (124 * gate + 120) * 16 * self.block_size
            self.readouts.append((index, other.row(index)[2] > 0))

    @staticmethod
    def _halves(x, length):
        if type(x) is not int or type(length) is not int or length < 1 or x < 0 or x.bit_length() > length:
            raise ValueError("the raw word must fit the given positive length")
        cut = length // 2
        return (x % (1 << cut)).bit_count() % 2, (x >> cut).bit_count() % 2

    def encode(self, x, length, u, v, switches):
        if u not in (0, 1) or v not in (0, 1) or not 0 <= switches < (1 << self.switch_count):
            raise ValueError("invalid masking seed")
        left, right = self._halves(x, length)
        return (left ^ u, right ^ v, switches), u ^ v

    def row(self, query, index):
        a, b, switches = query
        row = self.printer.row((a, b).__getitem__, index)
        block, offset = divmod(index, self.block_size)
        if block < self.switch_count and offset == 4 and (switches >> block) & 1:
            return row[0], row[1], -row[2]
        return row

    def seed_from_rows(self, x, length, read_row):
        left, right = self._halves(x, length)
        a, b = (int((read_row(i)[2] > 0) == positive) for i, positive in self.readouts)
        switches = sum(int(read_row(j * self.block_size + 4)[2] < 0) << j
                       for j in range(self.switch_count))
        return left ^ a, right ^ b, switches
