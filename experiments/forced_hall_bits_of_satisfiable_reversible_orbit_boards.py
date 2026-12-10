"""Always-deficient clock boards with a forced original selection bit."""

from succinct_reversible_orbits_in_a_fixed_matching_proof import ClockPermutation, Gate, QuantifiedClock


class MirroredClockBoard:
    """Conjugate the midpoint clean row to zero and mirror every work gate."""

    def __init__(self, work_bits, half_bits, forward_gate, *, spare_pair=False):
        self.forward_gate = forward_gate
        self.half = 1 << half_bits
        self.machine = ClockPermutation(half_bits+1, work_bits, self.gate)
        self.midpoint = self.half << work_bits
        self.s = self.midpoint
        self.t = self.midpoint ^ 1
        self.side = self.machine.side + (2 if spare_pair else 0)

    def gate(self, j):
        index = j if j < self.half else 2*self.half-1-j
        return self.forward_gate(index)

    def successor(self, v):
        if not 0 <= v < self.side:
            raise ValueError("Invalid public row")
        if v >= self.machine.side:
            return v ^ 1
        return self.midpoint ^ self.machine.step(v ^ self.midpoint)

    def neighbors(self, row):
        v = self.t if row == self.s else row
        return v, self.successor(v)

    def missing(self, row, column):
        return column in self.neighbors(row)


def source_board(prefix, clauses, *, spare_pair=False):
    source = QuantifiedClock(prefix, clauses)
    length = (1 << source.width)-1
    return MirroredClockBoard(source.width, (length-1).bit_length(), source.gate,
                              spare_pair=spare_pair)


def observed_clock_board(clock, *, spare_pair=False):
    """Copy the low data output of one whole lap, then reverse it on every input."""
    period = 1 << clock.clock_bits

    def forward(tick):
        if tick == period:
            return Gate(0, (1,))
        if tick > 2*period:
            return None
        index = tick if tick < period else 2*period-tick
        gate = clock.gate_at(index)
        if gate is None or not gate.permitted(clock.work_bits):
            return None
        return Gate(gate.target+1, tuple(i+1 for i in gate.controls))

    return MirroredClockBoard(clock.work_bits+1, clock.clock_bits+2, forward,
                              spare_pair=spare_pair)
