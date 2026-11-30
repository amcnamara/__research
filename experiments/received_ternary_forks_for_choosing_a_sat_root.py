"""Program SAT behind each non-exchange ternary table using two scope occurrences per site."""

from collections import defaultdict
from itertools import permutations


def fork_frame(mask):
    """Return an antipodal feasible pair whose distinguished input forces both outputs."""
    allowed = {x for x in range(8) if mask >> x & 1}
    for origin in sorted(allowed):
        if (origin ^ 7) not in allowed:
            continue
        for order in permutations(range(3)):
            trigger, a, b = (1 << i for i in order)
            forbidden = {origin ^ trigger, origin ^ trigger ^ a, origin ^ trigger ^ b}
            if allowed.isdisjoint(forbidden):
                return origin, order
    raise ValueError("the signed ternary table contains no one-way fork")


def fork_source(formula, mask):
    """Return signed local tables and source-coordinate readouts. Every raw fork uses mask."""
    tables, read, _ = build_fork_source(formula, mask)
    return tables, read


def build_fork_source(formula, mask, original_word=None):
    """Optionally extend an arbitrary old word, incurring exactly one failed factor per false tripled row."""
    origin, order = fork_frame(mask)
    if not formula or any(len(row) != 3 or len(set(map(abs, row))) != 3 or 0 in row for row in formula):
        raise ValueError("expected a nonempty proper ternary formula")
    rows = tuple(formula)*3
    variables = sorted({abs(v) for row in rows for v in row})
    logical = max(variables)
    physical = 0
    ends = defaultdict(list)
    tables = {}
    values = dict(original_word) if original_word is not None else None
    lifted = {} if values is not None else None

    def new_wire():
        nonlocal logical
        logical += 1
        return logical

    def sites(n):
        nonlocal physical
        physical += n
        return tuple(range(physical-n+1, physical+1))

    def attach(wires, allowed, flips=(0, 0, 0)):
        ports = sites(3)
        tables[ports] = allowed
        for w, port, bit in zip(wires, ports, flips, strict=True):
            ends[w].append((port, bit))
            if values is not None:
                lifted[port] = values[w] ^ bit

    def tree(signal, leaves, invert=False):
        half = len(leaves)//2
        chunks = (leaves[:half], leaves[half:])
        children = [chunk[0] if len(chunk) == 1 else new_wire() for chunk in chunks]
        if values is not None:
            state = values[signal] ^ invert
            for child in children:
                if values.setdefault(child, state) != state:
                    raise ArithmeticError("the root tree and its literal leaf disagree")
        wires = [0]*3
        flips = [(origin >> i) & 1 for i in range(3)]
        flips[order[0]] ^= invert
        for i, w in zip(order, [signal]+children, strict=True):
            wires[i] = w
        attach(wires, mask, flips)
        for w, chunk in zip(children, chunks, strict=True):
            if len(chunk) > 1:
                tree(w, chunk)

    leaves = defaultdict(lambda: ([], []))
    for row in rows:
        blocked = []
        for v in row:
            positive, negative, out = new_wire(), new_wire(), new_wire()
            if values is not None:
                bit = values[abs(v)]
                values[positive], values[negative] = 1-bit, bit
                values[out] = (1-bit) if v > 0 else bit
            leaves[abs(v)][0].append(positive)
            leaves[abs(v)][1].append(negative)
            control = 0 if v > 0 else 1
            allow = sum(1 << x for x in range(8) if (x >> control & 1) <= (x >> 2))
            attach((positive, negative, out), allow)
            blocked.append(out)
        attach(blocked, 127)
    for v in variables:
        pos, neg = leaves[v]
        tree(v, pos, invert=True)
        tree(v, neg)

    read = {}
    for w in sorted(ends):
        if len(ends[w]) != 2:
            raise ArithmeticError("a logical wire must have exactly two ends")
        value, free = sites(2)
        if values is not None:
            lifted[value], lifted[free] = values[w], 0
        for port, bit in ends[w]:
            allowed = sum(1 << x for x in range(8) if ((x ^ (x >> 1)) & 1) == bit)
            tables[(port, value, free)] = allowed
        if w in leaves:
            read[w] = value
    return tables, read, lifted
