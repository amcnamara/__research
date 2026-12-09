"""Audit the shared-table reader with affine address projections and Pauli expectations."""

from fractions import Fraction
from functools import lru_cache
from random import Random

from affine_charts_of_measured_clifford_witness_circuits import project, support, transform
from check_sparse_clifford_oracle_reader import literal, random_gate
from sparse_clifford_oracle_reader import Circuit, Gaussian, ONE, ZERO, SparseExecution, decide


class PointChecks:
    def __init__(self, run):
        self.run = run
        self.circuit = run.circuit
        self.kernels = self.circuit.kernels
        self.chart = lru_cache(maxsize=2048)(self.address_chart)

    def address_chart(self, source, stop):
        start, basis = source
        m, b = self.circuit.address_bits, self.circuit.work_bits
        initial = [('X', i) for i in range(m + b) if basis >> i & 1]
        return project(support(m + b, [*initial, *self.kernels.gates[start:stop]]), range(m))

    def candidates(self, threshold):
        seen = set()
        q = len(self.run.views)
        for stop, terms in self.run.views:
            for source, c in terms:
                chart = self.chart(source, stop)
                size = 1 << len(chart.directions)
                scale = 1 << self.kernels.hadamards[source[0]]
                if c.squared() * q * len(terms) ** 2 >= threshold * size * scale:
                    seen.update(chart.points())
        return seen

    def mass(self, address):
        total = Fraction()
        for stop, terms in self.run.views:
            weight = 0
            for word in range(1 << self.circuit.work_bits):
                basis = address | (word << self.circuit.address_bits)
                value = sum((c * self.kernels.amplitude(source, stop, basis)
                             for source, c in terms), ZERO)
                weight += value.squared()
            total += Fraction(weight, 1 << self.kernels.hadamards[stop])
        return total

    def heavy(self, threshold):
        return sorted(a for a in self.candidates(threshold) if self.mass(a) >= threshold)

    def acceptance(self):
        """Propagate the final Pauli backwards and evaluate only ordinary point amplitudes."""
        stop, terms = self.run.final
        pauli = [(0, 1 << self.circuit.output, 0)]
        for gate in reversed(self.kernels.gates[:stop]):
            prior = pauli[-1]
            for _ in range(3 if gate[0] == 'S' else 1):
                prior = transform(prior, gate)
            pauli.append(prior)
        phases = (ONE, Gaussian(0, 1), Gaussian(-1), Gaussian(0, -1))
        expectation = Fraction()
        ordered = sorted(terms)
        for j, ((later, basis), right) in enumerate(ordered):
            x, z, phase = pauli[stop - later]
            action = phases[(phase + 2 * (z & basis).bit_count()) % 4]
            for i in range(j + 1):
                source, left = ordered[i]
                entry = self.kernels.amplitude(source, later, basis ^ x).conjugate()
                value = left.conjugate() * right * entry * action
                if i == j:
                    assert value.imag == 0
                expectation += Fraction((1 if i == j else 2) * value.real,
                                        1 << self.kernels.hadamards[later])
        assert -1 <= expectation <= 1
        return (1 - expectation) / 2


def exhaustive_phases():
    rng = Random(215809)
    references = masses = candidates = rejected = 0
    thresholds = [Fraction(1, 3), Fraction(1), Fraction(2)]
    for case in range(14):
        width, extra = 2 + case % 2, 1 + (case // 2) % 3
        operations = [('H', 0), ('S', 0), ('H', width), ('CX', 0, width)]
        # Two adjacent uses of the same marked set must cancel even at one Clifford depth.
        for gate in [('phase',), ('bit', width), ('mark', 1), ('phase',), ('phase',)]:
            operations.append(gate)
            if gate != ('phase',) or len(operations) < 10:
                operations.extend(random_gate(rng, width + extra) for _ in range(4))
        operations.extend([('S', 0)] * 3 + [('H', 0), ('H', width)])
        circuit = Circuit(width, extra, operations, case % (width + extra))
        cells = 1 << width
        for mask in range(1 << cells) if width == 2 else rng.sample(range(1 << cells), 12):
            positives = {i for i in range(cells) if mask >> i & 1}
            reference = SparseExecution(circuit, positives)
            points = PointChecks(reference)
            answer, dense = literal(circuit, positives)
            assert points.acceptance() == reference.acceptance() == answer
            exact = [sum((Fraction(sum(v[i] for i in range(a, len(v), cells)), d)
                          for v, d in dense), Fraction()) for a in range(cells)]
            assert exact == [points.mass(a) for a in range(cells)]
            for threshold in thresholds:
                proposed = points.candidates(threshold)
                heavy = [i for i, mass in enumerate(exact) if mass >= threshold]
                assert points.heavy(threshold) == reference.heavy(threshold) == heavy
                candidates += len(proposed)
                rejected += len(proposed) - len(heavy)
            references += 1
            masses += cells
    assert rejected > 0
    print('Literal references, point masses, proposed cells, discarded cells',
          references, masses, candidates, rejected)


def adaptive_control(width, data):
    """Two consecutive diffuse phase reads are genuine, and cancel on every complete table."""
    walsh = [('H', j) for j in range(width)]
    gates = [('bit', width), *walsh, ('phase',), ('phase',), *walsh]
    for j in range(3):
        gates.extend([('H', j), ('phase',), ('H', j)])
    gates.append(('bit', width))
    circuit = Circuit(width, 1, gates, width)
    cells = 1 << width
    q = 7
    cap = min(cells, (36 * q ** 2) ** 2)
    threshold = Fraction(1, 36 * q * cap)
    true_ones = {i for i in range(8) if data >> i & 1}
    log = []
    result = decide(circuit, lambda i: int(i in true_ones), log)
    route = 0
    for j in range(3):
        other = route + (1 << j)
        if (route in true_ones) != (other in true_ones):
            route = other
    assert result == int((route in true_ones) != (0 in true_ones))
    known = set()
    for prediction, fresh in log:
        point = PointChecks(SparseExecution(circuit, known & true_ones))
        assert point.acceptance() == prediction
        assert tuple(i for i in point.heavy(threshold) if i not in known) == fresh
        known.update(fresh)
    return result, log


def check():
    exhaustive_phases()
    # The first positive changes a correct prediction; the second one repairs it.
    word = (1 << 0) | (1 << 5)
    result, _ = adaptive_control(3, word)
    big_result, big_log = adaptive_control(72, word)
    assert big_result == result == 0
    assert big_log == [(0, (0, 1, 2, 4)), (1, (3, 5)), (0, ())]
    print('72-bit table, active data byte, decision and actual adaptive rounds', word, result, big_log)


if __name__ == '__main__':
    check()
