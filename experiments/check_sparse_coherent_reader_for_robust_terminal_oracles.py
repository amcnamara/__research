"""Independent exact controls for a terminal bit with a public sparse circuit."""

import hashlib
from collections import defaultdict
from fractions import Fraction

from sparse_coherent_reader_for_robust_terminal_oracles import Layer, terminal_read


def walsh(width, offset=0, enabled=None):
    """A full Walsh block. Conditional identity columns need even width."""
    size = 1 << width
    mask = (size - 1) << offset
    if enabled is not None and width % 2:
        raise ValueError("an inactive integer column needs an even Walsh width")

    def column(state, read):
        if enabled is not None and not enabled(state):
            yield state, 1 << (width // 2)
            return
        source = (state & mask) >> offset
        base = state & ~mask
        for target in range(size):
            sign = -1 if (source & target).bit_count() % 2 else 1
            yield base | (target << offset), sign

    return Layer(size, column)


def rotation(position, scale, enabled=None):
    denominator = scale * scale + 1
    diagonal, cross = denominator - 2, 2 * scale
    bit = 1 << position

    def column(state, read):
        if enabled is not None and not enabled(state):
            return ((state, denominator),)
        return ((state, diagonal), (state ^ bit, -cross if state & bit else cross))

    return Layer(denominator ** 2, column)


def exact_masses(layers, address_of, read, dephase=None):
    """Propagate a full state, or a mixture indexed by a saved measurement."""
    ensemble = [{0: 1}]
    denominator = 1
    for step, layer in enumerate(layers, 1):
        following = []
        denominator *= layer.denominator_squared
        for vector in ensemble:
            next_vector = defaultdict(int)
            for source, value in vector.items():
                for target, weight in layer.column(source, read):
                    next_vector[target] += value * weight
            groups = defaultdict(dict)
            for target, value in next_vector.items():
                if value:
                    history = dephase[1](target) if dephase and step == dephase[0] else 0
                    groups[history][target] = value
            following.extend(groups.values())
        ensemble = following
    measured = defaultdict(int)
    for vector in ensemble:
        for state, value in vector.items():
            measured[address_of(state)] += value * value
    assert sum(measured.values()) == denominator
    return {y: Fraction(v, denominator) for y, v in measured.items()}


def route_site(step, prefix, bank, bit):
    return ((4 ** step + prefix) << 2) | (bank << 1) | bit


def phase_corridor(rounds, diffuse_rounds):
    # Low bits contain the four initial branches, a two-bit coherent port,
    # and the private leak flag. Higher bits contain the pointer and junk.
    main = lambda state: state & 3 != 3
    prefix_offset = 5
    junk_offset = prefix_offset + 2 * rounds
    junk_address = 4 ** rounds
    length = 2 + diffuse_rounds + 5 * rounds
    gates = [walsh(2), rotation(4, 1024 * (length + 1), lambda s: not main(s))]
    for j in range(diffuse_rounds):
        gates.append(walsh(2, junk_offset + 2 * j,
                           lambda s: not main(s) and bool(s & 16)))

    def phase_gate(step, bank):
        def column(state, read):
            phase = 0
            if main(state):
                prefix = (state >> prefix_offset) & (4 ** step - 1)
                for bit in range(2):
                    if state & (1 << (2 + bit)):
                        phase ^= read(route_site(step, prefix, bank, bit))
            return ((state, -1 if phase else 1),)

        return Layer(1, column)

    def transfer_port(offset):
        def column(state, read):
            if main(state):
                difference = ((state >> 2) ^ (state >> offset)) & 3
                state ^= (difference << 2) | (difference << offset)
            return ((state, 1),)

        return Layer(1, column)

    for step in range(rounds):
        gates.extend((walsh(2, 2, main), phase_gate(step, 0), phase_gate(step, 1),
                      walsh(2, 2, main), transfer_port(prefix_offset + 2 * step)))
    assert len(gates) == length

    def address_of(state):
        return (state >> prefix_offset) % junk_address if main(state) else junk_address

    return gates, address_of


def pointer(rounds, read):
    prefix = 0
    for step in range(rounds):
        digit = 0
        for bit in range(2):
            digit |= (read(route_site(step, prefix, 0, bit)) ^
                      read(route_site(step, prefix, 1, bit))) << bit
        prefix |= digit << (2 * step)
    return prefix


def recorded_table(function):
    calls = []

    def read(site):
        calls.append(site)
        return function(site)

    return read, calls


def phase_controls():
    gates, address = phase_corridor(1, 1)
    cases = 0
    for route_bits in range(16):
        route = lambda site: (route_bits >> (site - 4)) & 1
        expected = pointer(1, route)
        actual = exact_masses(gates, address, route)
        assert actual == {expected: Fraction(3, 4), 4: Fraction(1, 4)}
        # Save the private port immediately after the first routing phase.
        decohered = exact_masses(gates, address, route, (5, lambda s: (s >> 2) & 3))
        assert decohered == {0: Fraction(3, 16), 1: Fraction(3, 16),
                            2: Fraction(3, 16), 3: Fraction(3, 16), 4: Fraction(1, 4)}
        assert decohered[0] + decohered[1] == Fraction(3, 8)
        for data in range(32):
            read_route, routes = recorded_table(route)
            read_data, queries = recorded_table(lambda site: (data >> site) & 1)
            result = terminal_read(gates, address, read_route, read_data, 12)
            assert result.bit == (data >> expected) & 1
            assert result.method == "one" and queries == [expected]
            assert len(routes) == result.routing_reads == 4
            assert result.clipped_coordinates == 1
            cases += 1

    gates, address = phase_corridor(48, 48)

    def hidden(site):
        raw = site.to_bytes(max(1, (site.bit_length() + 7) // 8), "big")
        return hashlib.blake2s(raw).digest()[0] & 1

    truth = pointer(48, hidden)
    call, route_trace = recorded_table(hidden)
    data, data_calls = recorded_table(lambda site: int(site == truth))
    result = terminal_read(gates, address, call, data, 12)
    assert result.bit == 1 and result.addresses == (truth,) and data_calls == [truth]
    assert result.routing_reads == len(route_trace) == 192
    assert result.clipped_coordinates == 1 and result.peak_states <= 13
    print("coherent private corridor", cases, "finite reads; 48 rounds", truth,
          "route/data calls", len(route_trace), len(data_calls), "peak", result.peak_states,
          "columns", result.column_calls, "true histories", 3 * 4 ** 48)


def ternary_controls():
    # The nine-state Householder sends |0> to the uniform vector of amplitude 1/3.
    def nine_column(state, read):
        weights = (2,) + (-1,) * 8
        source, high = state & 15, state & ~15
        if source >= 9:
            yield state, 6
            return
        for target in range(9):
            value = 6 * int(source == target) - weights[source] * weights[target]
            if value:
                yield high | target, value

    def lookup(state, read):
        return ((state ^ (read((state & 15) // 3) << 4), 1),)

    gates = [Layer(36, nine_column), Layer(1, lookup), rotation(5, 8192)]
    address = lambda state: 2 * ((state & 15) // 3) + ((state >> 4) & 1)
    checks = 0
    for routing in range(8):
        route = lambda site: (routing >> site) & 1
        law = exact_masses(gates, address, route)
        assert len(law) == 3 and set(law.values()) == {Fraction(1, 3)}
        for values in range(64):
            data, data_calls = recorded_table(lambda y: (values >> y) & 1)
            result = terminal_read(gates, address, route, data, 6)
            assert result.method == "three" and set(data_calls) == set(law)
            assert result.bit == int(sum((values >> y) & 1 for y in law) >= 2)
            assert result.clipped_coordinates == 9
            assert all(Fraction(1, 4) < Fraction(w, result.denominator) < Fraction(1, 3)
                       for w in result.retained_numerators.values())
            checks += 1
    print("three true equal atoms after private clipping", checks, "decisions")


def frequent_irrelevant_control():
    # Fixed 16-qubit Walsh block. A full ordinary read may see a common
    # routing bit at mass 1/4. All of that mass is removed before those reads.
    def lookup(state, read):
        if state & 3 == 3:
            state ^= read((state >> 2) & 65535) << 18
        return ((state, 1),)

    gates = [walsh(2), walsh(16, 2, lambda s: s & 3 == 3), Layer(1, lookup)]
    address = lambda state: 0 if state & 3 != 3 else 1 + ((state >> 18) & 1)
    for fixed in (0, 1):
        route, trace = recorded_table(lambda site: fixed)
        data, end = recorded_table(lambda y: int(y == 0))
        result = terminal_read(gates, address, route, data, 3)
        assert result.bit and result.method == "one" and trace == [] and end == [0]
        assert result.clipped_coordinates == 65536
        assert Fraction(sum(result.retained_numerators.values()),
                        result.denominator) == Fraction(3, 4)
        assert exact_masses(gates, address, route) == {
            0: Fraction(3, 4), 1 + fixed: Fraction(1, 4)}
        assert len(trace) == 65536
    print("irrelevant hidden address", "lost mass 1/4; clipped 65536; routing calls 0")


def unbounded_fourier_control():
    # The printed block is a fixed Walsh on 16 bits. The reference transform
    # below uses butterflies rather than the path reader's column traversal.
    width = 16
    size = 1 << width
    hidden_word = 0xA73D

    def phase(state, read):
        parity = 0
        for bit in range(width):
            if state & (1 << bit):
                parity ^= read(bit)
        return ((state, -1 if parity else 1),)

    gates = [walsh(width), Layer(1, phase), walsh(width)]
    route, trace = recorded_table(lambda j: (hidden_word >> j) & 1)
    data = lambda y: int(y == hidden_word)
    clipped = terminal_read(gates, int, route, data, 1)
    assert clipped.method == "default" and clipped.bit == 0 and not trace
    assert clipped.clipped_coordinates == size
    phase_signs = [(-1 if (y & hidden_word).bit_count() % 2 else 1) for y in range(size)]
    stride = 1
    while stride < size:
        for start in range(0, size, 2 * stride):
            for pos in range(start, start + stride):
                a, b = phase_signs[pos], phase_signs[pos + stride]
                phase_signs[pos], phase_signs[pos + stride] = a + b, a - b
        stride *= 2
    assert phase_signs[hidden_word] == size and sum(map(abs, phase_signs)) == size
    answer = sum(route(i) << i for i in range(width))
    assert data(answer) == 1 and len(trace) == width
    print("unbounded relevant support", size, "wrong K=1 default 0, exact 1, direct 16+1")


def parent_fork_controls():
    # One H-phase-H block is explicitly computed for each freshly addressed
    # row. In a multi-step binary tree its two entries select a parity digit.
    for steps in (1, 2, 3):
        nodes = (1 << steps) - 1
        routes = range(1 << (2 * nodes)) if steps < 3 else range(0, 1 << 14, 37)
        for record in routes:
            prefix = 0
            for depth in range(steps):
                node = (1 << depth) - 1 + prefix
                signs = [1 - 2 * ((record >> (2 * node + z)) & 1) for z in (0, 1)]
                coeffs = [signs[0] + signs[1], signs[0] - signs[1]]
                chosen = int(coeffs[1] != 0)
                assert coeffs[chosen] ** 2 == 4 and coeffs[1 - chosen] == 0
                assert chosen == (((record >> (2 * node)) ^ (record >> (2 * node + 1))) & 1)
                prefix = 2 * prefix + chosen

    for width in (2, 3, 4, 5):
        size = 1 << width
        phases = [1 - 2 * int((i & 3) == 3) for i in range(size)]
        law = [Fraction(sum(a * (-1 if (v & i).bit_count() % 2 else 1)
                            for i, a in enumerate(phases)) ** 2, size ** 2)
               for v in range(size)]
        assert law[:4] == [Fraction(1, 4)] * 4 and not any(law[4:])
        assert sum(law[:2]) == Fraction(1, 2)
        quiet = [sum(-1 if (v & i).bit_count() % 2 else 1 for i in range(size))
                 for v in range(size)]
        assert quiet == [size] + [0] * (size - 1)
    print("parent H-phase-H binary parity and four-atom invalid terminal table")


if __name__ == "__main__":
    parent_fork_controls()
    phase_controls()
    ternary_controls()
    frequent_irrelevant_control()
    unbounded_fourier_control()
