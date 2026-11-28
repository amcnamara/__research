"""Finite-window marked orientation proposals on the repeated native OR cycle."""

from itertools import combinations
from random import SystemRandom


HEAD, MARK, VALUE, CHANGE, OUTPUT, LOW, MID, HIGH = range(8)


def _window(k, length):
    if k < 4 or k % 2 or not 4 <= length <= k:
        raise ValueError("expected an even cycle and a window between 4 and its size")


def _native_cnot(leaf, port, to_head):
    """The first path bit and the selected endpoint on every edge in parallel."""
    target = HEAD if to_head else leaf
    yield ("H", target)
    yield ("row", leaf, port)
    if (leaf-1) % 4 < 2:
        yield ("phase", leaf, 32)
    yield ("H", target)


def _swap(leaf, port):
    yield from _native_cnot(leaf, port, True)
    yield from _native_cnot(leaf, port, False)
    yield from _native_cnot(leaf, port, True)


def leaf_controlled_flip(controls, target):
    """Controlled X on first-path registers at one site orbit, using the clean head."""
    roles = (*controls, target)
    if (not 2 <= len(roles) <= 6 or len(set(roles)) != len(roles)
            or any(role not in range(1, 8) for role in roles)):
        raise ValueError("need distinct leaf roles and one to five controls")
    if len(controls) == 1:
        yield from _native_cnot(controls[0], 0, True)
        yield from _native_cnot(target, 0, False)
        yield from _native_cnot(controls[0], 0, True)
        return
    yield ("H", target)
    # pi / 2^(number of roles - 1) in units of pi/32.
    unit = 1 << (6-len(roles))
    for size in range(1, len(roles)+1):
        phase = unit if size % 2 else -unit
        for subset in combinations(roles, size):
            if size == 1:
                yield ("phase", subset[0], phase)
            else:
                for leaf in subset:
                    yield from _native_cnot(leaf, 0, True)
                yield ("phase", HEAD, phase)
                for leaf in reversed(subset):
                    yield from _native_cnot(leaf, 0, True)
    yield ("H", target)


def window_native_gates(k, length):
    """Yield the translation-invariant pulse program with one-site phases in pi/32 units."""
    _window(k, length)
    for _ in range(length):
        for bit in (LOW, MID, HIGH):
            yield ("X", bit)
        yield from leaf_controlled_flip((LOW, MID, HIGH, MARK, VALUE), OUTPUT)
        for bit in (LOW, MID, HIGH):
            yield ("X", bit)
        # Use the old low bits as carry controls before changing them.
        yield from leaf_controlled_flip((MARK, LOW, MID), HIGH)
        yield from leaf_controlled_flip((MARK, LOW), MID)
        yield from leaf_controlled_flip((MARK,), LOW)
        yield from leaf_controlled_flip((CHANGE,), VALUE)
        for leaf in (MARK, VALUE):
            yield from _swap(leaf, 1)
            yield from _swap(leaf, 0)
    yield from _swap(OUTPUT, 0)


def window_registers(marks, values, differences, length):
    """Return measured heads and final moving registers for one basis input."""
    k = len(marks)
    _window(k, length)
    if (len(values) != k or len(differences) != k or
            any(x not in (0, 1) for row in (marks, values, differences) for x in row)):
        raise ValueError("expected three equally sized binary input registers")
    marks, values = tuple(marks), tuple(values)
    counts, heads = [0]*k, [0]*k
    for _ in range(length):
        for i in range(k):
            if marks[i]:
                if counts[i] == 0:
                    heads[i] ^= values[i]
                counts[i] = (counts[i]+1) % 8
        values = tuple(v ^ d for v, d in zip(values, differences))
        marks = marks[-1:] + marks[:-1]
        values = values[-1:] + values[:-1]
    return tuple(heads), marks, values


def window_herald(heads, final_marks, final_values, differences, length):
    """Certify a draw using only measured registers, with no distinguished position."""
    k = len(heads)
    _window(k, length)
    if any(heads[i] ^ heads[(i+1) % k] != differences[i] for i in range(k)):
        return False
    # Conditional on consistent differences this check costs exactly one fair
    # bit constraint per independent marked register, except for the free phase.
    if any(mark and value != head for mark, value, head in zip(final_marks, final_values, heads)):
        return False
    count = sum(final_marks[:length])
    for i in range(k):
        if not 1 <= count <= 8:
            return False
        count += final_marks[(i+length) % k] - final_marks[i]
    return True


def attempt(cycle, length, rng):
    """Draw the measured output and its translation-invariant success flag."""
    _window(cycle.k, length)
    block = length//2
    marks = [int(rng.randrange(block) == 0) for _ in range(cycle.k)]
    values = [rng.randrange(2) for _ in range(cycle.k)]
    odds = cycle.wall_odds
    differences = [int(rng.randrange(odds.numerator + odds.denominator) >= odds.numerator)
                   for _ in range(cycle.k)]
    heads, end_marks, end_values = window_registers(marks, values, differences, length)
    return heads, window_herald(heads, end_marks, end_values, differences, length)


def sample_conditioned(cycle, length, rng=None):
    """Return an exact full native draw and number of window-circuit trials."""
    rng = SystemRandom() if rng is None else rng
    trials = 0
    while True:
        heads, success = attempt(cycle, length, rng)
        trials += 1
        if success:
            return cycle.complete(heads, rng), trials
