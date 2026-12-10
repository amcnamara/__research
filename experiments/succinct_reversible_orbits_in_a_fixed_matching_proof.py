"""Local two-entry rows for the reversible-clock reduction to the protected stock verdict."""

from collections.abc import Callable
from dataclasses import dataclass


@dataclass(frozen=True)
class Gate:
    target: int
    controls: tuple[int, ...] = ()

    def permitted(self, width):
        indices = (self.target, *self.controls)
        return (len(self.controls) <= 2 and len(set(indices)) == len(indices)
                and all(0 <= i < width for i in indices))

    def apply(self, word):
        if all(word >> i & 1 for i in self.controls):
            return word ^ (1 << self.target)
        return word


def matrix_value(clauses, assignment):
    return all(any(bool(assignment >> (abs(lit)-1) & 1) == (lit > 0)
                   for lit in clause) for clause in clauses)


@dataclass(frozen=True)
class QuantifiedClock:
    """A prenex QBF with a CNF matrix. The first variable is assignment bit zero."""

    prefix: str
    clauses: tuple[tuple[int, ...], ...]

    def __post_init__(self):
        if (any(q not in "AE" for q in self.prefix)
                or any(not 1 <= abs(lit) <= len(self.prefix)
                       for clause in self.clauses for lit in clause)):
            raise ValueError("Expected quantified variables and signed one-based literals")

    @property
    def width(self):
        # Both the clock and the work register have this many bits.
        return 2*len(self.prefix)+1

    def gate(self, tick):
        if not 0 <= tick < 1 << self.width:
            raise ValueError("Clock address out of range")
        if tick == (1 << self.width)-1:
            return None
        assignment = 0
        target = 0
        for level, quantifier in enumerate(self.prefix):
            left = 2*level+1
            right = left+1
            child_length = (1 << (self.width-2*(level+1)))-1
            if 2*child_length <= tick < 2*child_length+3:
                index = tick-2*child_length
                if index == 2:
                    return Gate(target, (left, right))
                if quantifier == "E":
                    return Gate(target, (left if index == 0 else right,))
                return None
            if tick >= 2*child_length+3:
                # The last two segments undo right and left in reverse gate order.
                tick = 4*child_length+2-tick
            if tick < child_length:
                target = left
            else:
                tick -= child_length
                target = right
                assignment |= 1 << level
        assert tick == 0
        return Gate(target) if matrix_value(self.clauses, assignment) else None


@dataclass(frozen=True)
class ClockPermutation:
    clock_bits: int
    work_bits: int
    gate_at: Callable[[int], Gate | None]

    def __post_init__(self):
        if self.clock_bits < 1 or self.work_bits < 1:
            raise ValueError("Both widths must be positive")

    @property
    def side(self):
        return 1 << (self.clock_bits+self.work_bits)

    def step(self, name, *, backwards=False):
        if not 0 <= name < self.side:
            raise ValueError("State outside the two registers")
        clock, work = divmod(name, 1 << self.work_bits)
        mask = (1 << self.clock_bits)-1
        tick = (clock-1) & mask if backwards else clock
        gate = self.gate_at(tick)
        if gate is not None and gate.permitted(self.work_bits):
            work = gate.apply(work)
        following = tick if backwards else (clock+1) & mask
        return following << self.work_bits | work

    def missing(self, row, column, s=0, t=1):
        if not 0 <= row < self.side or not 0 <= column < self.side:
            raise ValueError("Cell outside the square board")
        base = t if row == s else row
        return column == base or column == self.step(base)


def quantified_board(prefix, clauses):
    source = QuantifiedClock(prefix, clauses)
    return ClockPermutation(source.width, source.width, source.gate)


def same_orbit(successor, side, s, t):
    current = s
    for _ in range(side):
        if current == t:
            return True
        current = successor(current)
        if current == s:
            break
    return False
