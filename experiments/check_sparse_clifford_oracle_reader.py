"""Compare named adaptive reads and phase-sensitive kernels with literal gates."""

from fractions import Fraction
from itertools import product
from random import Random

from reflections_on_a_shared_quantum_table import adaptive_decision, reflected_probability
from sparse_clifford_oracle_reader import Circuit, Gaussian, ONE, ZERO, SparseExecution, binary_sum, decide


def literal(circuit, positives):
    qubits = circuit.address_bits + circuit.work_bits
    size = 1 << qubits
    address = (1 << circuit.address_bits) - 1
    v = [ONE] + [ZERO] * (size - 1)
    denominator = 1
    query_views = []
    for gate in circuit.gates:
        op, *args = gate
        if op in ("phase", "bit"):
            query_views.append(([x.squared() for x in v], denominator))
        if op in ("phase", "mark", "S"):
            for z in range(size):
                if op == "S":
                    if z >> args[0] & 1:
                        v[z] = Gaussian(0, 1) * v[z]
                elif ((z & address) in positives if op == "phase" else (z & address) == args[0]):
                    v[z] = ZERO - v[z]
            continue
        target = 1 << args[-1]
        for z in range(size):
            if z & target:
                continue
            y = z ^ target
            if op == "H":
                v[z], v[y] = v[z] + v[y], v[z] - v[y]
            elif (op == "X" or (op == "CX" and z >> args[0] & 1)
                  or (op == "bit" and (z & address) in positives)):
                v[z], v[y] = v[y], v[z]
        if op == "H":
            denominator *= 2
    assert sum(a.squared() for a in v) == denominator
    return Fraction(sum(a.squared() for i, a in enumerate(v) if i >> circuit.output & 1),
                    denominator), query_views


def reflection_circuit(stages, address_bits, reflections=True):
    gates = []
    walsh = [("H", i) for i in range(address_bits)]
    for j in range(stages):
        if reflections:
            gates.extend([("phase",), *walsh, ("mark", 0), *walsh, ("phase",)])
        gates.extend([("H", j), ("phase",), ("H", j)])
    return Circuit(address_bits, 1, [*gates, ("bit", address_bits)], address_bits)


def random_gate(rng, qubits):
    first, second = rng.sample(range(qubits), 2)
    op = rng.choice(("H", "H", "X", "S", "CX"))
    return (op, first, second) if op == "CX" else (op, first)


def check_kernels():
    rng = Random(143001)
    gauss_rng = Random(143002)
    sums = 0
    for n in range(8):
        limit = 1 << (n + 1)
        for _ in range(96):
            terms = [(gauss_rng.randrange(limit), gauss_rng.randrange(limit))
                     for _ in range(gauss_rng.randrange(11))]
            pins = [gauss_rng.randrange(limit) for _ in range(gauss_rng.randrange(n + 2))]
            expected = 0
            for word in range(1 << n):
                augmented = 1 | (word << 1)
                if any((pin & augmented).bit_count() & 1 for pin in pins):
                    continue
                parity = sum((a & augmented).bit_count() * (b & augmented).bit_count()
                             for a, b in terms) % 2
                expected += 1 - 2 * parity
            assert binary_sum(n, terms, pins) == expected
            sums += 1
    print("Constrained binary quadratic sums:", sums)
    masses = supports = cross_phases = heavy_lists = 0
    for sample in range(8):
        width = 2 if sample < 5 else 3
        work = 1 + sample % 2
        total = width + work
        operations = [("H", 0), ("S", 0), ("CX", 0, width), ("H", 1)]
        for q in [("phase",), ("bit", width), ("mark", 1), ("phase",)]:
            operations.extend([q, *(random_gate(rng, total) for _ in range(3))])
        operations.extend([("H", width), ("S", width), ("H", width)])
        circuit = Circuit(width, work, operations, width)
        kernels = circuit.kernels
        end = len(kernels.gates)
        for _ in range(12):
            start, stop = sorted(rng.choices(range(end + 1), k=2))
            source = start, rng.randrange(1 << total)
            seed, shifts = kernels.support(source, stop)
            points = {seed}
            for shift in shifts:
                points |= {p ^ shift for p in points}
            amplitudes = [kernels.amplitude(source, stop, p) for p in range(1 << total)]
            assert {p for p, a in enumerate(amplitudes) if a != ZERO} == points
            assert len({amplitudes[p].squared() for p in points}) == 1
            other = rng.randrange(stop + 1), rng.randrange(1 << total)
            mask = rng.randrange(1 << total)
            val = rng.randrange(1 << total) & mask
            exact = sum((a.conjugate() * kernels.amplitude(other, stop, p)
                         for p, a in enumerate(amplitudes) if p & mask == val), ZERO)
            assert kernels.overlap(source, other, stop, mask, val) == exact
            cross_phases += bool(exact.imag)
            supports += 1
        n = 1 << width
        words = range(1 << n) if width == 2 else [rng.randrange(1 << n) for _ in range(9)]
        for word in words:
            positive = {z for z in range(n) if word >> z & 1}
            run = SparseExecution(circuit, positive)
            answer, dense = literal(circuit, positive)
            assert run.acceptance() == answer
            point_weights = []
            for bits in range(width + 1):
                mask = n - (1 << (width - bits))
                for prefix in range(1 << bits):
                    value = prefix << (width - bits)
                    expected = sum(Fraction(sum(a for i, a in enumerate(v) if i & mask == value), d)
                                   for v, d in dense)
                    assert run.query_mass(mask, value) == expected
                    if bits == width:
                        point_weights.append(expected)
                    masses += 1
            for threshold in (Fraction(1, 8), Fraction(1, 2), Fraction(1)):
                assert run.heavy(threshold) == [p for p, w in enumerate(point_weights) if w >= threshold]
                heavy_lists += 1
    assert cross_phases > 0
    print("Projected query masses, exact support/overlap tests, imaginary overlaps, heavy lists:",
          masses, supports, cross_phases, heavy_lists)


def read_test(circuit, stages, positive, expect_wrong=False):
    actual = []

    def read(address):
        assert address not in actual
        actual.append(address)
        return int(address in positive)

    ideal = []

    def ideal_read(address):
        ideal.append(address)
        return int(address in positive)

    truth = adaptive_decision(stages, ideal_read)
    log = []
    got = decide(circuit, read, log)
    assert got == truth
    wrong = 0
    for prediction, newly_read in log:
        if prediction != truth:
            assert set(newly_read) & positive & set(ideal)
            wrong += 1
    if expect_wrong:
        assert wrong > 0
    return len(actual), len(log), wrong


def check_adaptive():
    count = sum_reads = wrong = 0
    for width in (2, 3):
        circuit = reflection_circuit(width, width, False)
        n = 1 << width
        for table in product((0, 1), repeat=n):
            positive = {i for i, bit in enumerate(table) if bit}
            reads, _, mistakes = read_test(circuit, width, positive)
            sum_reads += reads
            wrong += mistakes
            count += 1
    assert wrong
    print("Unrestricted common-table decisions, named reads, charged wrong rounds:", count, sum_reads, wrong)

    # Literal public sparse reflection and the very same incoming table.
    circuit = reflection_circuit(2, 6)
    for positive in (set(), {1, 3}, {0, 2, 7}):
        expected, _ = literal(circuit, positive)
        bits = [int(i in positive) for i in range(64)]
        assert expected == reflected_probability(2, bits)
        assert SparseExecution(circuit, positive).acceptance() == expected
        read_test(circuit, 2, positive)
    print("Three reflected shared-table completions matched both exact circuit implementations.")

    # Exponentially diffuse addresses are filtered by stabilizer support size.
    # Selecting the last sibling requires a second, changed sparse completion.
    wide = reflection_circuit(2, 40)
    positive = {1, 3}
    reads, rounds, misses = read_test(wide, 2, positive, expect_wrong=True)
    assert (reads, rounds, misses) == (4, 3, 2)
    trace = []
    assert decide(wide, lambda p: int(p in positive), trace) == 1
    assert trace == [(0, (0, 1, 2)), (0, (3,)), (1, ())]
    print("40-bit reflected execution:", reads, "actual reads,", rounds, "rounds,", misses, "wrong.")


if __name__ == "__main__":
    check_kernels()
    check_adaptive()
