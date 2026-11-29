"""Compile a balanced Boolean formula into one closed chordless signed-addition residual."""

from dataclasses import dataclass

from boolean_search_in_quaternary_additions import Packet, named_packet_word
from recovering_quaternary_addition_from_signed_packets import DIGITS, signed_packet


SWAP = (0, 2, 1, 3)
NOT = (2, 3, 0, 1)


def balanced(op, terms):
    terms = list(terms)
    if not terms:
        raise ValueError("a nonempty list of terms is required")
    while len(terms) > 1:
        combined = [(op, terms[i], terms[i+1]) for i in range(0, len(terms)-1, 2)]
        if len(terms) % 2:
            combined.append(terms[-1])
        terms = combined
    return terms[0]


def clause_formula(clauses, *, reference=False):
    clauses = tuple(map(tuple, clauses))
    if not clauses or any(len(row) != 3 or any(type(x) is not int or not x for x in row)
                          for row in clauses):
        raise ValueError("expected a nonempty Boolean 3-CNF")
    names = sorted({abs(x) for row in clauses for x in row})
    formula = balanced("and", (balanced("or", row) for row in clauses))
    if reference:
        switch = names[-1]+1
        zero = balanced("and", [-switch, *(-x for x in names)])
        formula = ("or", zero, ("and", switch, formula))
        names.append(switch)
    return names, formula


@dataclass(frozen=True)
class Wire:
    register: int
    frame: tuple = DIGITS

    def apply(self, permutation):
        return Wire(self.register, tuple(permutation[x] for x in self.frame))


@dataclass(frozen=True)
class Step:
    left: Wire
    right: Wire
    output: Wire
    subtract: bool

    def packet(self):
        wires = ((self.output, self.right, self.left) if self.subtract
                 else (self.left, self.right, self.output))
        return tuple(w.register for w in wires), tuple(w.frame for w in wires)


class QuaternaryFormulaTree:
    """Every original raw low bit is Boolean; auxiliary raw labels and high bits are free."""

    def __init__(self, variables, formula):
        self.variables = tuple(variables)
        if not self.variables or len(set(self.variables)) != len(self.variables):
            raise ValueError("distinct Boolean variable names are required")
        self.count = 0
        self.inputs = {v: self._new() for v in self.variables}
        self.dummies = []
        self.steps = []
        result = self._expression(formula)
        zero_left = self._comb([self._dummy() for _ in range(3)])
        zero_right = self._comb([self._dummy() for _ in range(3)])
        self.root = (result, zero_left, zero_right.apply(NOT))
        specs = [step.packet() for step in self.steps]
        specs.append((tuple(w.register for w in self.root), tuple(w.frame for w in self.root)))
        self.registers = tuple((2*i+1, 2*i+2) for i in range(self.count))
        self.packets = []
        # All frames are bit swaps and bit complements. Each packet has two private names.
        last = 2*self.count
        for ports, frames in specs:
            first = last+1
            local = tuple(self.registers[e] for e in ports)
            (_, rows), last = signed_packet(local, (0,1,2), frames, last)
            if last != first+1:
                raise AssertionError("a formula frame introduced an unexpected alias")
            self.packets.append(Packet(ports,frames,rows,first))
        self.names = last
        self.rows = tuple(row for packet in self.packets for row in packet.rows)

    def _new(self):
        wire = Wire(self.count)
        self.count += 1
        return wire

    def _dummy(self):
        wire = self._new()
        self.dummies.append(wire)
        return wire

    def _add(self, left, right, *, subtract=False):
        output = self._new()
        self.steps.append(Step(left, right, output, subtract))
        return output

    def _comb(self, triple, *, project=False):
        order = triple*4
        result = self._add(order[0], order[1])
        for j in range(2, len(order)):
            result = self._add(result, order[j], subtract=(project and j == 9))
        return result

    def _expression(self, formula):
        if type(formula) is int:
            result = self._comb([self.inputs[abs(formula)], self._dummy(), self._dummy()], project=True)
            return result if formula > 0 else result.apply(NOT)
        op, left, right = formula
        if op == "parity":
            return self._add(self._expression(left), self._expression(right))
        if op not in ("and","or"):
            raise ValueError("supported Boolean operators are and, or and parity")
        def half():
            a, b = self._expression(left), self._expression(right)
            if op == "or":
                a, b = a.apply(NOT), b.apply(NOT)
            return self._add(a.apply(SWAP), b.apply(SWAP)).apply(SWAP)
        result = self._add(half(), half())
        return result.apply(NOT) if op == "or" else result

    def digits(self, bits, *, high=0, dummy=0):
        if not (0 <= bits < 1 << len(self.variables) and 0 <= high < 1 << len(self.variables)
                and 0 <= dummy < 1 << (2*len(self.dummies))):
            raise ValueError("input lies outside the declared external digits")
        digits = [0]*self.count
        for i, wire in enumerate(self.inputs.values()):
            digits[wire.register] = ((bits >> i)&1) + 2*((high >> i)&1)
        for i, wire in enumerate(self.dummies):
            digits[wire.register] = (dummy >> (2*i))&3
        for step in self.steps:
            a = step.left.frame[digits[step.left.register]]
            b = step.right.frame[digits[step.right.register]]
            digits[step.output.register] = (a-b if step.subtract else a+b) % 4
        return digits

    def lift(self, bits, *, high=0, dummy=0):
        digits = self.digits(bits,high=high,dummy=dummy)
        word = 0
        for packet in self.packets:
            word |= named_packet_word(self.registers, packet, digits)
        return word

    def read(self, word):
        return sum(((word >> (self.registers[w.register][0]-1))&1) << i
                   for i,w in enumerate(self.inputs.values()))
