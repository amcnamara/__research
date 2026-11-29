"""Cut paths and zero-work native losses when a whole neighboring class is free."""

from fractions import Fraction

from congruence_classes_on_the_cold_selector_torus import origin_class
from visible_residue_selector_patterns import CROSS, label, move


def adjacent_cycles(side, modulus, axis):
    """Cycles of the one shear that stays in the neighboring congruence class."""
    if axis not in (0, 1):
        raise ValueError("unknown shear axis")
    core = origin_class(side, modulus)
    remaining = {(r+int(axis == 0), c+int(axis == 1)) for r, c in core}
    cycles = []
    while remaining:
        start = min(remaining)
        cycle, v = [], start
        while v in remaining:
            remaining.remove(v)
            cycle.append(v)
            v = move(v, axis, 0, 1, side)
        if v != start:
            raise ArithmeticError("the internal shear failed to close")
        cycles.append(tuple(cycle))
    return cycles


def selector(row, col, modulus, changed):
    return int(label(CROSS, (row, col)) or (row % modulus, col % modulus) in changed)


def zero_work_native(side, modulus, changed):
    """Exact count and total original cyclic loss. Raw names use literal row-major order."""
    if modulus < 12 or modulus % 12 or side % modulus:
        raise ValueError("expected a twelve-divisible period of the torus")
    n = side**2//2
    total = missed = 0
    for initial in range(4):
        states = {initial: (1, 0)}
        for i in range(n):
            row, col = divmod(i, side)
            pin = selector(row, col, modulus, changed)
            clause = selector(row + side//2, col, modulus, changed)
            next_states = {}
            for state, (weight, first) in states.items():
                if state >> 1 and not pin:
                    continue
                for bit in (0, 1):
                    failed = int(state == bit == 0)
                    if failed and clause:
                        continue
                    successor = 2*(state & 1) + bit
                    a, b = next_states.get(successor, (0, 0))
                    next_states[successor] = a+weight, b+first+failed*weight
            states = next_states
        a, b = states.get(initial, (0, 0))
        total += a
        missed += b
    return total, missed


def limiting_loss(modulus, horizontal=False, vertical=False):
    """Loss per native triple for the four completed congruence patterns."""
    count = Fraction(4, 7) if vertical else Fraction(1, 3)
    if horizontal:
        count += Fraction(1, 3)
    return count/modulus**2
