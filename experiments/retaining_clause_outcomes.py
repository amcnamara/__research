"""Raw proper-clause feedback and a small discrete-log computation in word coordinates."""

from fractions import Fraction as Q
from itertools import product
from math import atan, cos, pi, sin, sqrt, tan


def flipped(state, target, controls=()):
    mask = sum(1 << bit for bit in controls)
    out = [0] * len(state)
    for word, amplitude in enumerate(state):
        dest = word ^ (1 << target) if word & mask == mask else word
        out[dest] = amplitude
    return out


def raw_test(state, vector, sites):
    """Project directly onto the tensor cube of a real normalized vector."""
    forbidden = [Q(0)] * len(state)
    mask = sum(1 << site for site in sites)
    for exterior in range(len(state)):
        if exterior & mask:
            continue
        local = []
        for bits in product((0, 1), repeat=3):
            word = exterior
            coefficient = Q(1)
            for site, bit in zip(sites, bits):
                word |= bit << site
                coefficient *= vector[bit]
            local.append((word, coefficient))
        amplitude = sum(state[word] * coefficient for word, coefficient in local)
        for word, coefficient in local:
            forbidden[word] = amplitude * coefficient
    return forbidden, [v - w for v, w in zip(state, forbidden)]


def exact_clause_gates():
    # Bits 0,1 are spectators, 2 is the probe, 3 the data, 4 the reference,
    # and 5 an untouched system entangled with the initial data.
    checks = 0
    for c, s in [(Q(12, 13), Q(5, 13)), (Q(24, 25), Q(7, 25)),
                 (Q(60, 61), Q(11, 61))]:
        t = (c - s) / (c + s)
        d = (c, -s)
        seed, _ = raw_test([Q(1)] * 8, d, (0, 1, 2))
        assert sum(v * v for v in seed) / 8 == (t * t / (1 + t * t)) ** 3
        assert (c + s) ** 2 / 2 == 1 / (1 + t * t)
        for coeff in [(1, 2, -3, 5), (0, 1, 2, 0), (1, 1, 1, 1)]:
            def data(word):
                return coeff[((word >> 3) & 1) + 2 * ((word >> 5) & 1)]

            inputs = [d[w & 1] * d[(w >> 1) & 1] * data(w)
                      * (-1) ** ((w >> 4) & 1) for w in range(64)]
            controlled = flipped(flipped(inputs, 4, (2, 3)), 3, (2,))
            for outcome, projected in enumerate(raw_test(controlled, d, (0, 1, 2))):
                if outcome:
                    # Undo J, reversing the phase-kickback and flip gates.
                    projected = flipped(flipped(projected, 3), 4, (3,))
                basis = (s, c) if outcome else d
                for w, amplitude in enumerate(projected):
                    bit = (w >> 3) & 1
                    a, b = coeff[2 * (w >> 5):2 * (w >> 5) + 2]
                    expected = (c * a + s * b, -s * a + c * b)[bit]
                    expected *= d[w & 1] * d[(w >> 1) & 1] * basis[(w >> 2) & 1]
                    expected *= (-1) ** ((w >> 4) & 1)
                    assert amplitude == expected
                    checks += 1
            # On the plus-sector uniform data, neither the controlled gates
            # nor the feedback change the remaining data's amplitudes.
        uniform = [d[w & 1] * d[(w >> 1) & 1] for w in range(64)]
        controlled = flipped(flipped(uniform, 4, (2, 3)), 3, (2,))
        assert controlled == uniform
        for outcome, projected in enumerate(raw_test(controlled, d, (0, 1, 2))):
            if outcome:
                projected = flipped(flipped(projected, 3), 4, (3,))
            for w, amplitude in enumerate(projected):
                assert amplitude == projected[w & 7]
    return checks


class RealCircuit:
    """Simulate normalized good-sector branches, recording both actual probe outcomes."""

    def __init__(self, nbits, repeats):
        self.state = [1 / sqrt(1 << nbits)] * (1 << nbits)
        self.repeats = repeats
        self.angle = pi / (8 * repeats)
        self.t = (1 - tan(self.angle)) / (1 + tan(self.angle))
        self.outcomes = [0, 0]

    def rotate(self, bit, angle):
        units = round(angle / self.angle)
        assert abs(angle - units * self.angle) < 1e-12
        c = cos(self.angle)
        s = sin(self.angle) if units < 0 else -sin(self.angle)
        orientation = 1 if units < 0 else -1
        for _ in range(abs(units)):
            outcome = (sum(self.outcomes) * 17 + 11) % 7 < 3
            self.outcomes[outcome] += 1
            for word in range(len(self.state)):
                if word & (1 << bit):
                    continue
                mate = word ^ (1 << bit)
                a, b = self.state[word], self.state[mate]
                if outcome:
                    # Pass Kraus for the chosen orientation, then inverse byproduct.
                    u = abs(s) * a - orientation * c * b
                    v = abs(s) * b + orientation * c * a
                    a, b = orientation * v, -orientation * u
                else:
                    a, b = c * a + s * b, -s * a + c * b
                self.state[word], self.state[mate] = a, b

    def hadamard(self, bit):
        for w in range(len(self.state)):
            if w & (1 << bit):
                self.state[w] *= -1
        self.rotate(bit, pi / 4)

    def controlled_rotation(self, bit, controls, angle):
        self.rotate(bit, angle / 2)
        self.state = flipped(self.state, bit, controls)
        self.rotate(bit, -angle / 2)
        self.state = flipped(self.state, bit, controls)

    def qft4(self, low, imag):
        high = low + 1
        self.hadamard(high)
        self.controlled_rotation(imag, (low, high), pi / 2)
        self.hadamard(low)
        for target, control in [(low, high), (high, low), (low, high)]:
            self.state = flipped(self.state, target, (control,))


def modular_word_clauses(h, bit_index, bit_wanted):
    """Four-row tables for the three output bits of public modular exponentiation."""
    # Variables 0,1 hold x, 2..4 the residue, 5..7 permanently zero.
    clauses = []
    for k in range(3):
        for x in range(4):
            truth = (pow(2, x, 5) >> k) & 1
            clauses.append(((0, 1, 2 + k), (x & 1, x >> 1, 1 - truth)))
        clauses.append(((2 + k, 5, 6), (1 - ((h >> k) & 1), 0, 0)))
    clauses.append(((bit_index, 5, 6), (1 - bit_wanted, 0, 0)))
    clauses.extend(((5, 6, 7), row) for row in product((0, 1), repeat=3) if any(row))
    return clauses


def verifies(word, clauses):
    return all(tuple((word >> i) & 1 for i in sites) != forbidden
               for sites, forbidden in clauses)


def logarithm_control():
    peak_error = 0
    budget = None
    verified = 0
    for h in range(1, 5):
        circuit = RealCircuit(8, repeats=3)
        # Bits 0,1 and 2,3 are already uniform word registers a and b.
        # Bits 4..6 hold a group element. Bit 7 carries imaginary amplitudes.
        for bit in range(4, 8):
            circuit.rotate(bit, -pi / 4)
        prepared = [0.0] * len(circuit.state)
        for w, amp in enumerate(circuit.state):
            a, b = w & 3, (w >> 2) & 3
            label = (pow(2, a, 5) * pow(h, b, 5)) % 5
            prepared[w ^ (label << 4)] = amp
        circuit.state = prepared
        circuit.qft4(0, 7)
        circuit.qft4(2, 7)
        prob = [sum(amp * amp for w, amp in enumerate(circuit.state) if w % 16 == pair)
                for pair in range(16)]
        assert abs(sum(prob) - 1) < 1e-12
        truth = next(x for x in range(4) if pow(2, x, 5) == h)
        for uv, p in enumerate(prob):
            u, v = uv & 3, uv >> 2
            expected = 0.25 if v == (u * truth) % 4 else 0
            peak_error = max(peak_error, abs(p - expected))
        for j, bit in product(range(2), range(2)):
            clauses = modular_word_clauses(h, j, bit)
            hits = [w for w in range(256) if verifies(w, clauses)]
            assert len(hits) == int(((truth >> j) & 1) == bit)
            success = 0
            for uv, p in enumerate(prob):
                u, v = uv & 3, uv >> 2
                if u % 2:
                    x = (pow(u, -1, 4) * v) % 4
                    raw = x | (pow(2, x, 5) << 2)
                    success += p * verifies(raw, clauses)
            assert abs(success - 0.5 * bool(hits)) < 1e-12
            verified += 1
        assert all(n > 0 for n in circuit.outcomes)
        budget = tuple(circuit.outcomes)
    assert peak_error < 1e-12
    return verified, budget, peak_error


def departure_controls():
    costs = []
    for r in (2, 4, 16, 64, 256, 1024):
        t = (1 - tan(pi / (8 * r))) / (1 + tan(pi / (8 * r)))
        assert abs(r * atan((1 - t) / (1 + t)) - pi / 8) < 1e-12
        costs.append((r * (1 - t), r * (1 - t) ** 2))
    assert all(a[0] < b[0] and a[1] > b[1] for a, b in zip(costs, costs[1:]))
    return costs[-1]


def line_and_reset_controls():
    old = (0, 4, 6, 9)
    private = ((1, 2, 3), (5, 7, 8))
    desired = ((1, 1, 1), (0, 0, 0))
    pins = {i: b for sites, bits in zip(private, desired) for i, b in zip(sites, bits)}
    source = [((0, 4, 6), (0, 1, 1)), ((4, 6, 9), (1, 0, 0))]
    clauses = list(source)
    for sites, bits in zip(private, desired):
        clauses.extend((sites, v) for v in product(range(2), repeat=3) if v != bits)
    for j in range(8):
        sites = tuple(range(j, j + 3))
        index = next(i for i in sites if i in pins)
        clauses.append((sites, tuple(1 - pins[i] if i == index else 0 for i in sites)))
    for word in range(1024):
        expected = verifies(word, source) and all((word >> i) & 1 == b for i, b in pins.items())
        assert verifies(word, clauses) == expected
    # Route three nonadjacent wire operands by adjacent swaps. Apply the
    # Toffoli on the first three positions and restore the physical ordering.
    labels = list(range(10))
    swaps = []
    for place, wire in enumerate((9, 3, 6)):
        k = labels.index(wire)
        while k > place:
            swaps.append((k - 1, k))
            labels[k - 1], labels[k] = labels[k], labels[k - 1]
            k -= 1
    def move(w, a, b):
        if (w >> a ^ w >> b) & 1:
            return w ^ (1 << a | 1 << b)
        return w
    for w in range(1024):
        y = w
        for a, b in swaps:
            y = move(y, a, b)
        if y & 3 == 3:
            y ^= 4
        for a, b in reversed(swaps):
            y = move(y, a, b)
        assert y == (w ^ (1 << 6) if (w >> 9) & (w >> 3) & 1 else w)
    # Raw endpoint reset, tested as a channel on old/private matrix units.
    # Distinct endpoints leave distinguishable classical transcripts.
    endpoints = []
    histories = []
    target = (1, 1, 1)
    for row in product(range(2), repeat=3):
        current, transcript = row, []
        for f in product(range(2), repeat=3):
            if f == target:
                continue
            hit = current == f
            transcript.append(hit)
            if hit:
                current = target
        endpoints.append(current)
        histories.append(tuple(transcript))
    assert len(set(histories)) == 8 and set(endpoints) == {target}
    count = 0
    for i, j, x, y in product(range(4), range(4), range(8), range(8)):
        before_trace = (i,j) if x == y else None
        after_trace = (i,j) if histories[x] == histories[y] else None
        assert before_trace == after_trace
        count += 1
    return len(clauses), 1024, count


if __name__ == '__main__':
    print('Exact full-projector corrected-gate amplitudes:', exact_clause_gates())
    print('Proper-verifier log bit cases, outcome counts per circuit, largest Fourier error:',
          logarithm_control())
    print('Line clauses, routed words, endpoint matrix units:', line_and_reset_controls())
    print('Linear and squared departure for one eighth-turn in 1024 increments:',
          departure_controls())
