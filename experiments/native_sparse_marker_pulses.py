"""Dyadic predecessor markers compiled into translation-equivariant native row phases.

All leaf numbers are one-based signed-clause slots on each outgoing edge.
Role zero is the head. The anchor and the second path bits are pinned to zero.
The raw leaves may start in any superposition. Starting with clean work wires,
the circuit preserves the raw leaves, XORs the marker into leaf one, and
restores every work wire, including the head.
"""

from dataclasses import dataclass
from itertools import product
from random import Random

from equivariant_sparse_markers import markers


def scales(length):
    if type(length) is not int or length < 1 or length & (length - 1):
        raise ValueError("the largest radius must be a positive power of two")
    return tuple(1 << j for j in reversed(range(1, length.bit_length())))


@dataclass(frozen=True)
class MarkerLayout:
    radii: tuple
    raw: tuple
    blocked: tuple
    live: tuple
    first: int
    second: int
    output: int = 1


def marker_layout(k, length):
    """Allocate the output and workspace among the actual 4 ceil(log2 k) leaves."""
    radii = scales(length)
    if type(k) is not int or k < 4 or k % 2 or 2*length >= k:
        raise ValueError("expected an even cycle longer than twice the largest radius")
    d = len(radii)
    if 3*d+4 > 4*(k-1).bit_length():
        raise ValueError("the allocation exceeds the printed first path leaves")
    return MarkerLayout(radii, tuple(range(2, d+2)), tuple(range(d+2, 2*d+2)),
                        tuple(range(2*d+2, 3*d+3)), 3*d+3, 3*d+4)


def _block_flag(radius, raw, blocked, first, second):
    # Two scratch fields collect *raw*, even when those predecessors are unmarked.
    for j in range(1, 2*radius+1):
        yield ("right", raw)
        yield ("xor", raw, first if j <= radius else second)
    yield ("xor", first, blocked)
    yield ("xor", second, blocked)
    yield ("and", first, second, blocked)  # a OR b = a XOR b XOR ab
    for j in reversed(range(1, 2*radius+1)):
        yield ("xor", raw, first if j <= radius else second)
        yield ("left", raw)


def _extend_prefix(live, raw, blocked, following, scratch):
    # Involution on a clean scratch: following ^= live AND !raw AND !blocked.
    yield ("not", raw)
    yield ("not", blocked)
    yield ("and", live, raw, scratch)
    yield ("and", scratch, blocked, following)
    yield ("and", live, raw, scratch)
    yield ("not", blocked)
    yield ("not", raw)


def marker_steps(k, length):
    layout = marker_layout(k, length)
    levels = tuple(zip(layout.radii, layout.raw, layout.blocked))
    for radius, raw, blocked in levels:
        yield from _block_flag(radius, raw, blocked, layout.first, layout.second)
    yield ("not", layout.live[0])
    for i, (_, raw, blocked) in enumerate(levels):
        # Charging only the first eligible success makes XOR equal the union.
        yield ("and", layout.live[i], raw, layout.output)
        yield from _extend_prefix(layout.live[i], raw, blocked, layout.live[i+1], layout.first)
    yield ("xor", layout.live[-1], layout.output)
    for i in reversed(range(len(levels))):
        _, raw, blocked = levels[i]
        yield from _extend_prefix(layout.live[i], raw, blocked, layout.live[i+1], layout.first)
    yield ("not", layout.live[0])
    for radius, raw, blocked in reversed(levels):
        yield from _block_flag(radius, raw, blocked, layout.first, layout.second)


def _cnot(leaf, port, to_head):
    target = 0 if to_head else leaf
    yield ("H", target)
    yield ("row", leaf, port)
    if (leaf-1) % 4 < 2:
        yield ("phase", leaf, 4)
    yield ("H", target)


def _swap(leaf, port):
    yield from _cnot(leaf, port, True)
    yield from _cnot(leaf, port, False)
    yield from _cnot(leaf, port, True)


def _native_step(step):
    op, a, *rest = step
    if op == "not":
        yield ("H", a)
        yield ("phase", a, 4)
        yield ("H", a)
    elif op == "xor":
        yield from _cnot(a, 0, True)
        yield from _cnot(rest[0], 0, False)
        yield from _cnot(a, 0, True)
    elif op == "and":
        b, target = rest
        yield ("H", target)
        for leaf in (a, b, target):
            yield ("phase", leaf, 1)
        for subset in ((a, b), (a, target), (b, target), (a, b, target)):
            for leaf in subset:
                yield from _cnot(leaf, 0, True)
            yield ("phase", 0, 1 if len(subset) == 3 else -1)
            for leaf in reversed(subset):
                yield from _cnot(leaf, 0, True)
        yield ("H", target)
    elif op in ("right", "left"):
        ports = (1, 0) if op == "right" else (0, 1)
        for port in ports:
            yield from _swap(a, port)
    else:
        raise ValueError("unknown logical step")


def native_marker_gates(k, length):
    """Yield parallel ('row',leaf,port), ('H',role), ('phase',role,pi/4 units).

    A row instruction phases by pi the original endpoint row on every edge.
    For leaf j its clause slot is j-1. The local row index is zero on the
    left port and 6 (bare) or 8 (decorated) on the right port, zero-based.
    """
    for step in marker_steps(k, length):
        yield from _native_step(step)


def marker_cost(k, length):
    """Exact count of sequential parallel native cost layers and allocated leaves."""
    layout = marker_layout(k, length)
    # Per radius: twice a 4R-shift, 4R+2 XOR, one Toffoli computation,
    # plus one reporting Toffoli and two three-Toffoli prefix updates.
    return 72*sum(layout.radii) + 174*len(layout.radii) + 3, layout.second


def _basis_checks():
    counts = 0
    rng = Random(20261128)
    for k, length in ((4, 1), (6, 2), (10, 4), (18, 8), (34, 16)):
        layout = marker_layout(k, length)
        mask = (1 << k)-1
        source_rows = (product(range(mask+1), repeat=len(layout.raw)) if length <= 2 else
                       (tuple(rng.getrandbits(k) for _ in layout.raw) for _ in range(96)))
        logical = tuple(marker_steps(k, length))
        assert sum(g[0] == "row" for g in native_marker_gates(k, length)) == marker_cost(k, length)[0]
        for source in source_rows:
            raw = [tuple((x >> i) & 1 for i in range(k)) for x in source]
            expected = sum(v << i for i, v in enumerate(markers(raw))) if raw else mask
            for old_output in (0, rng.getrandbits(k)):
                wire = [0]*(layout.second+1)
                for leaf, value in zip(layout.raw, source):
                    wire[leaf] = value
                wire[layout.output] = old_output
                start = wire.copy()
                for op, a, *rest in logical:
                    if op == "right":
                        wire[a] = (wire[a] << 1 & mask) | wire[a] >> (k-1)
                    elif op == "left":
                        wire[a] = (wire[a] >> 1) | ((wire[a] & 1) << (k-1))
                    elif op == "xor":
                        wire[rest[0]] ^= wire[a]
                    elif op == "and":
                        wire[rest[1]] ^= wire[a] & wire[rest[0]]
                    else:
                        assert op == "not"
                        wire[a] ^= mask
                start[layout.output] ^= expected
                assert wire == start
                counts += 1
    return counts


def _literal_checks():
    from alternating_heads_in_native_phases import cycle_clauses
    from check_sat_loss_at_five_row_junctions import print_native

    count = 0
    for k in (6, 10, 18):
        clauses = cycle_clauses(k)
        per_edge = 4*(k-1).bit_length()
        for decorated in (False, True):
            anchor, _, blocks = print_native(clauses, decorated)
            for e in range(k):
                for leaf in range(1, per_edge+1):
                    block = blocks[e*per_edge+leaf-1]
                    mover = -block[0][1]
                    for port, position in ((0, 0), (1, 6+2*decorated)):
                        head = (e+port) % k+1
                        row = block[position]
                        assert set(map(abs, row)) == {head, mover, anchor if not port else mover+3+decorated}
                        for active, bit in product(range(2), repeat=2):
                            failed = not any(({mover:active, head:bit}.get(abs(x), 0) ^ (x < 0))
                                             for x in row)
                            correction = active * ((leaf-1) % 4 < 2)
                            assert failed ^ correction == active * bit
                            count += 1
    return count


def _native_macro_checks():
    """Certify the emitted local unitaries exactly on every basis input at k=6.

    Each amplitude numerator is stored in the integer basis 1,z,z²,z³,
    where z=exp(i*pi/4). All paths share the denominator sqrt(2)^num_H.
    Every translate of a local gate acts on disjoint wires. The two swaps
    of a shift are verified separately, allowing both scratch-head values.
    """
    from alternating_heads_in_native_phases import cycle_clauses
    from check_sat_loss_at_five_row_junctions import print_native

    k, length = 6, 2
    count = 0
    zero = (0,)*4
    for decorated in (False, True):
        _, _, blocks = print_native(cycle_clauses(k), decorated)
        local = {}
        for step in set(marker_steps(k, length)):
            op, a, *rest = step
            if op in ("right", "left"):
                ports = (1, 0) if op == "right" else (0, 1)
                for port in ports:
                    local["swap", a, port] = tuple(_swap(a, port))
                assert tuple(_native_step(step)) == local["swap", a, ports[0]] + local["swap", a, ports[1]]
            else:
                local[step] = tuple(_native_step(step))
        for step, gates in local.items():
            op, a, *rest = step
            leaves = [a] if op == "swap" else [a, *rest]
            roles = [0, *leaves]
            assert len(set(roles)) == len(roles)
            for start in range(1 << len(roles)):
                if start & 1 and op != "swap":
                    continue
                state = [zero]*(1 << len(roles))
                state[start] = (1, 0, 0, 0)
                h_count = 0
                for gate, role, *params in gates:
                    bit = 1 << roles.index(role)
                    if gate == "H":
                        h_count += 1
                        for word in range(len(state)):
                            if word & bit:
                                continue
                            u, v = state[word], state[word|bit]
                            state[word] = tuple(x+y for x, y in zip(u, v))
                            state[word|bit] = tuple(x-y for x, y in zip(u, v))
                    elif gate == "row":
                        port, = params
                        block = blocks[role-1]
                        row = block[6+2*decorated if port else 0]
                        mover = -block[0][1]
                        for word, amplitude in enumerate(state):
                            values = {mover:bool(word & bit), 1+port:bool(word & 1)}
                            if not any(values.get(abs(v), False) ^ (v < 0) for v in row):
                                state[word] = tuple(-x for x in amplitude)
                    else:
                        assert gate == "phase"
                        power, = params
                        for word, amplitude in enumerate(state):
                            if word & bit:
                                rotated = [0]*4
                                for j, value in enumerate(amplitude):
                                    exponent = (j+power) % 8
                                    rotated[exponent % 4] = value if exponent < 4 else -value
                                state[word] = tuple(rotated)
                if op == "swap":
                    expected = ((start & 1) << 1) | (start >> 1)
                elif op == "not":
                    expected = start ^ 2
                elif op == "xor":
                    expected = start ^ ((start & 2) << 1)
                else:
                    assert op == "and"
                    expected = start ^ (8 if (start & 6) == 6 else 0)
                assert h_count % 2 == 0
                assert state[expected] == (1 << (h_count//2), 0, 0, 0)
                assert all(amp == zero for i, amp in enumerate(state) if i != expected)
                count += 1
    return count


if __name__ == "__main__":
    print("Marker permutations with all work restored", _basis_checks())
    print("Literal signed endpoint phases on both printers", _literal_checks())
    print("Exact local gate columns from the native marker circuit", _native_macro_checks())
