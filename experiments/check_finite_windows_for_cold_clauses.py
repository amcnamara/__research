"""Literal controls for the ordered-window cold partition certificate."""

from itertools import product
from types import SimpleNamespace

from check_planar_cold_clause_partition import pair_rows
from counted_boundaries_on_a_private_clause_cycle import BITS, CountedClauseCycle, CyclePacket, loss
from finite_windows_for_cold_clauses import (
    COLD, block_partition_interval, conditional_interval, native_tables, split_cycle, window_mass,
)
from noncommuting_signed_boundary_counts import order_fixture, typed_cycle


def chain_fixture(length):
    marks = [(i + 1, i + 2) for i in range(length)]
    core = [row for j, (a, b) in enumerate(marks)
            for bits in ((0, 1), (1, 0))
            for row in pair_rows(a, b, bits, length + 2 + j)]
    return typed_cycle(core, marks, [(j % 2, 1 - j % 2) for j in range(length)],
                       tuple(range(length)))


def triangle_fixture(copies):
    marks = ((1, 2), (2, 3), (3, 1))
    core = [row for j, (a, b) in enumerate(marks) for bits in ((0, 1), (1, 0))
            for row in pair_rows(a, b, bits, 4 + j)]
    packets = []
    for j, edge in enumerate(marks):
        h, right, z = 7 + j, 7 + (j + 1) % 3, 10 + j
        rows = [row for bits in ((0, 0), (1, 1)) for row in pair_rows(*edge, bits, h)] * copies
        packets.append(CyclePacket(edge, h, right, (z,), tuple([*rows, (h, right, z)])))
    return CountedClauseCycle(core, packets)


def main():
    checked = 0
    for k in range(3, 7):
        law = chain_fixture(k)
        assert law.trace_witness is not None
        tables = native_tables(law)
        core_z = law.core.partition()
        p = COLD / (1 + COLD)
        for stride in (1, 2, 3, 4, 22):
            cuts, windows, d = split_cycle(law, stride)
            assert stride * d <= sum(len(f.packet.rows) for f in law.transfers)
            assert sorted([*cuts, *(i for w in windows for i in w)]) == list(range(k))
            averaged = 0
            for word in product(BITS, repeat=k):
                actual = window_mass(tables, range(k), word, True)
                lo, hi = conditional_interval(law, word, stride)
                assert lo <= actual <= hi
                averaged += p ** sum(word) * (1 - p) ** (k - sum(word)) * hi
                checked += 1
            assert block_partition_interval(law, stride) == (COLD**d * core_z * averaged,
                                                             core_z * averaged)
    for grouped in (False, True):
        law, _, _ = order_fixture(3, grouped)
        k = len(law.transfers)
        tables = native_tables(law)
        assert k == 56 and len(law.clauses) == 850
        for bits in [(0,) * k, (1,) * k, tuple(j % 2 for j in range(k))]:
            lo, hi = conditional_interval(law, bits)
            assert lo <= window_mass(tables, range(k), bits, True) <= hi
        try:
            block_partition_interval(law)
        except ValueError as e:
            assert 'two windows' in str(e)
        else:
            raise AssertionError("overlapping planar windows should fail the certificate")
    small = triangle_fixture(16)
    assert len(small.clauses) == 207
    losses = [loss(small.clauses, dict(enumerate(bits, 1))) for bits in product(BITS, repeat=12)]
    assert min(losses) == 18
    full_z = sum(COLD ** v for v in losses)
    assert block_partition_interval(small) == (full_z, full_z)
    for n in range(22, 90):
        costs = [(19 * j + n) % 17 + 1 for j in range(n)]
        fake = SimpleNamespace(transfers=[SimpleNamespace(packet=SimpleNamespace(rows=range(c)))
                                          for c in costs])
        _, windows, d = split_cycle(fake)
        assert 22 * d <= sum(costs) and max(map(len, windows)) <= 42
    for t in (22, 44, 66):
        labels = list(range(t)) * 3
        for j in range(0, len(labels), 22):
            w = labels[j + 1:j + 22]
            assert len(set(w)) == len(w)
        deleted = 195 * t // 22
        excess = 256 * (18 - 6) * t - (11 * t + 1) - 128 * deleted
        assert excess > 6 * 207 * t
    print(f"{checked} exact boundary intervals, 20 block contractions, two 850-clause layouts, "
          "4096 triangle words and three growing-family bounds passed.")


if __name__ == "__main__":
    main()
