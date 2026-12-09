"""Independent literal quantum gates and real multilinear degree of the reader."""

from fractions import Fraction
from random import Random


def hadamard(vector, wire):
    stride = 1 << wire
    for base in range(0, len(vector), 2 * stride):
        for a in range(base, base + stride):
            b = a + stride
            x, y = vector[a], vector[b]
            vector[a], vector[b] = x + y, x - y


def table_phase(vector, table):
    for address, mark in enumerate(table):
        if mark:
            vector[address] = -vector[address]


def cached(stages, lookup):
    p = 0
    value = lookup(0)
    for j in range(stages):
        sibling = lookup(p + (1 << j))
        if value != sibling:
            p += 1 << j
        value = sibling
    return value


def literal_stages(stages, table):
    width = stages + 4
    size = 1 << width
    state = [1] + [0] * (size - 1)
    phase = denominator = 1
    p = 0
    for j in range(stages):
        table_phase(state, table)
        for site in range(width):
            hadamard(state, site)
        state[0] *= -1
        for site in range(width):
            hadamard(state, site)
        table_phase(state, table)
        if j == 0:
            assert all(state) and sum(x * x for x in state) == size ** 2
        hadamard(state, j)
        table_phase(state, table)
        hadamard(state, j)
        denominator *= 2 * size
        phase *= 1 - 2 * table[p]
        other = p + (1 << j)
        p = other if table[other] != table[p] else p
        assert sum(x * x for x in state) == denominator ** 2
        assert (2 * denominator - 2 * phase * state[p]) * size <= 4 * (j + 1) ** 2 * denominator
    actual = Fraction(sum(x * x for x, bit in zip(state, table) if bit), denominator ** 2)
    assert table[p] == cached(stages, table.__getitem__)
    error = abs(actual - table[p])
    assert error <= Fraction(4 * stages ** 2, size) <= Fraction(9, 32)
    return actual, error


def coefficients(values):
    result = values.copy()
    for k in range((len(values) - 1).bit_length()):
        step = 1 << k
        for base in range(0, len(values), step * 2):
            for i in range(base + step, base + 2 * step):
                result[i] -= result[i - step]
    return result


def leaf_condition(stages, branch, table):
    """The two complementary sign patterns consistent with a leaf address."""
    addresses = [0]
    initial_values = [0]
    p = 0
    for j in range(stages - 1):
        direction = branch >> j & 1
        addresses.append(p + (1 << j))
        initial_values.append(initial_values[-1] ^ direction)
        p |= direction << j
    agrees = sum((table >> a & 1) == v for a, v in zip(addresses, initial_values))
    return agrees in (0, stages)


def check():
    rng = Random(834179)
    gate_runs = stage_checks = truth_tables = restriction_count = sensitive_flips = 0
    largest_error = Fraction()
    full_degrees = []
    for r in range(1, 9):
        unit_sites = [0] + [1 << j for j in range(r)]
        restricted = []
        for word in range(1 << (r + 1)):
            table = {pos: word >> j & 1 for j, pos in enumerate(unit_sites)}
            result = cached(r, lambda x: table.get(x, 0))
            assert result == int(bool(word >> r) and word % (1 << r) in (0, (1 << r) - 1))
            restricted.append(result)
            restriction_count += 1
        degree = r + int(r % 2 == 0)
        assert max(i.bit_count() for i, c in enumerate(coefficients(restricted)) if c) == degree
        if r >= 2:
            marked = 1 << r
            assert all(restricted[marked] != restricted[marked ^ (1 << i)] for i in range(r + 1))
            sensitive_flips += r + 1
        if r <= 4:
            truth = []
            for word in range(1 << (1 << r)):
                leaf = [a for a in range(1 << (r - 1)) if leaf_condition(r, a, word)]
                assert len(leaf) == 1
                value = word >> (leaf[0] + (1 << (r - 1))) & 1
                assert value == cached(r, lambda address: word >> address & 1)
                truth.append(value)
            got = max(i.bit_count() for i, c in enumerate(coefficients(truth)) if c)
            assert got == degree
            truth_tables += len(truth)
            full_degrees.append(got)
        for trial in range(9):
            size = 1 << (r + 4)
            table = [rng.getrandbits(1) for _ in range(size)]
            if trial < 2:
                table = [int(i == (1 << (r - 1))) ^ trial for i in range(size)]
            prob, error = literal_stages(r, table)
            if trial >= 2:
                other, _ = literal_stages(r, [1 ^ v for v in table])
                assert other == 1 - prob
                stage_checks += r
                gate_runs += 1
            largest_error = max(largest_error, error)
            stage_checks += r
            gate_runs += 1
    reads = []

    def oracle(address):
        reads.append(address)
        return ((address >> 3) ^ (address * 97 + 19)).bit_count() & 1

    big = 257
    result = cached(big, oracle)
    assert len(set(reads)) == len(reads) == big + 1 and max(reads).bit_length() == big
    print('Complete active tables, exact real degrees', truth_tables, full_degrees)
    print('Restricted tables, sensitive flips', restriction_count, sensitive_flips)
    print('Literal whole gate runs, normalized intermediate comparisons', gate_runs, stage_checks)
    print('Largest observed error', float(largest_error), 'large reader', len(reads), result)


if __name__ == '__main__':
    check()
