"""Make an untranslated degree-three addition network with one or two known witnesses."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import product

from boolean_search_in_quaternary_additions import SWAP
from learning_quaternary_witness_codes import addition_clauses


TILE = ((1, 3, 0), (1, 4, 2), (2, 5, 3), (3, 6, 4), (4, 7, 5), (0, 5, 6), (1, 7, 6))
OUTLETS = (0, 2, 7)
ADDER = addition_clauses()


def star(a, b):
    return SWAP[(a+b) % 4]


@dataclass(frozen=True)
class DirectPacket:
    ports: tuple
    swaps: tuple = (False, False, True)

    def rows(self, register_count, ordinal):
        low, high = [], []
        for v, crossed in zip(self.ports, self.swaps):
            low.append(2*v+1+int(crossed))
            high.append(2*v+2-int(crossed))
        first = 2*(register_count+ordinal)+1
        names = (0, *low, *high, first, first+1)
        return tuple(tuple(names[abs(x)] if x > 0 else -names[-x] for x in row) for row in ADDER)

    def encoded(self, digits):
        return tuple(SWAP[digits[v]] if flip else digits[v] for v, flip in zip(self.ports, self.swaps))


class ReferenceCircuit:
    """Produce each internal signal once. Other equations check the computed values."""

    def __init__(self, formula):
        formula = tuple(map(tuple, formula))
        if not formula or any(len(row) != 3 or any(type(x) is not int or x == 0 for x in row)
                              for row in formula):
            raise ValueError("a nonempty list of Boolean triple clauses is required")
        self.variables = sorted({abs(x) for row in formula for x in row})
        self.signals = len(self.variables)+1
        self.inputs = {v: j for j, v in enumerate(self.variables, start=1)}
        self.equations = []
        self.producers = []
        switch = 0

        def gate(a, b):
            c = self.signals
            self.signals += 1
            self.equations.append((a, b, c))
            self.producers.append((a, b, c))
            return c

        self.equations.append((switch, switch, switch))
        # At phase one a double application fixes only digit one.
        for x in (switch, *self.inputs.values()):
            middle = gate(x, None)
            self.equations.append((middle, None, x))
        positive = {lit for row in formula for lit in row if lit > 0}
        false_if_positive = {}
        for v, x in self.inputs.items():
            middle = gate(switch, x)
            self.equations.append((middle, middle, x))
            if v in positive:
                total = gate(middle, None)
                false_if_positive[v] = gate(total, total)
        for row in formula:
            u, v, w = (false_if_positive[x] if x > 0 else self.inputs[-x] for x in row)
            both = gate(u, v)
            pair = gate(both, both)
            last = gate(pair, w)
            self.equations.append((last, last, None))

    def evaluate(self, phase, switch, word):
        values = {None: phase, 0: switch}
        for j, v in enumerate(self.variables):
            values[self.inputs[v]] = (word >> j) & 1
        for a, b, c in self.producers:
            values[c] = star(values[a], values[b])
        return values


class DirectBooleanPrint:
    """All ordinary packets compute star; a single optional change selects the zero phase."""

    def __init__(self, formula, guard=None):
        if guard not in (None, "input", "output"):
            raise ValueError("guard must be None, input or output")
        self.guard = guard
        self.logic = ReferenceCircuit(formula)
        groups = defaultdict(list)
        self.links = []
        body = []
        self.register_count = 0

        def new():
            self.register_count += 1
            return self.register_count-1

        for equation in self.logic.equations:
            ports = []
            for signal in equation:
                if signal is None:
                    ports.append(None)
                else:
                    v = new()
                    groups[signal].append(v)
                    ports.append(v)
            body.append(tuple(ports))
        self.groups = dict(groups)
        for signal, sites in groups.items():
            for x, y in zip(sites, sites[1:]):
                t = new()
                self.links.append((signal, t))
                body.extend(((x, None, t), (y, None, t)))
        # The pure guard is another true phase equality on the same three sockets.
        body.append((None, None, None))
        demand = sum(ports.count(None) for ports in body)
        joins = max(0, (demand-1)//3)
        self.tiles = []
        self.packets = []
        sockets = []
        for _ in range(2*joins+1):
            tile = tuple(new() for _ in range(8))
            self.tiles.append(tile)
            self.packets.extend(DirectPacket(tuple(tile[v] for v in p)) for p in TILE)
            sockets.append([tile[v] for v in OUTLETS])
        for i in range(joins):
            ports = tuple(sockets[j].pop() for j in (2*i, 2*i+1, 2*i+2))
            self.packets.append(DirectPacket(ports))
        free = iter(x for group in sockets for x in group)
        for j, ports in enumerate(body):
            names = tuple(next(free) if x is None else x for x in ports)
            swaps = (False, False, True)
            if guard is not None and j == len(body)-1:
                swaps = (True, False, True) if guard == "input" else (False, False, False)
            self.packets.append(DirectPacket(names, swaps))
        self.width = 2*(self.register_count+len(self.packets))

    def rows(self):
        return tuple(row for j, p in enumerate(self.packets) for row in p.rows(self.register_count, j))

    def digits(self, phase, switch, old):
        if phase not in (0, 1) or switch not in (0, 1) or not 0 <= old < 1 << len(self.logic.variables):
            raise ValueError("phase, switch or Boolean input out of range")
        values = self.logic.evaluate(phase, switch, old)
        data = [0]*self.register_count
        for signal, sites in self.groups.items():
            for x in sites:
                data[x] = values[signal]
        for signal, t in self.links:
            data[t] = star(values[signal], phase)
        for tile in self.tiles:
            for v in tile:
                data[v] = phase
        return data

    def named_word(self, digits):
        if len(digits) != self.register_count or any(x not in range(4) for x in digits):
            raise ValueError("supply one two-bit digit per register")
        data = bytearray((self.width+7)//8)
        for v, d in enumerate(digits):
            data[v//4] |= d << (2*(v % 4))
        for j, p in enumerate(self.packets, start=self.register_count):
            a, b, _ = p.encoded(digits)
            helpers = ((a ^ b) >> 1) + 2*(a & b & 1)
            data[j//4] |= helpers << (2*(j % 4))
        return int.from_bytes(data, "little")

    def read(self, named_word):
        switch = (named_word >> (2*self.groups[0][0])) & 1
        old = sum(((named_word >> (2*self.groups[self.logic.inputs[v]][0])) & 1) << j
                  for j, v in enumerate(self.logic.variables))
        return switch, old

    def aligned(self):
        return tuple(DirectPacket(packet.ports, (False,)*3) for packet in self.packets)


def tile_table():
    """Eliminate all digits of the tile with its three indicated outlets visible."""
    result = defaultdict(list)
    for digits in product(range(4), repeat=8):
        if all(star(digits[a], digits[b]) == digits[c] for a, b, c in TILE):
            result[tuple(digits[v] for v in OUTLETS)].append(digits)
    return dict(result)
