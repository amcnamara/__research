"""Replay projected permissions in the full clause alphabet, plus the binary RS evaluation."""

from itertools import product
from random import Random

from a_binary_matroid_threshold_on_literal_sat_permissions import (
    EvaluationField, MatroidPermissionPrint, reed_solomon_program,
)
from sat_witness_inversions_on_permissions_and_binary_addresses import (
    clause_catalogue, false_polynomials, rank_of, row_holds,
)


def canonical(row):
    return tuple(sorted(row, key=abs))


def physical_projections():
    comparisons = zero_rows = coordinates = 0
    for dim, columns, cutoff, names in ((3, tuple(range(1,8)), 3, None),
                                        (3, tuple(range(1,8)), 2, None),
                                        (2, (0,1,1,2,3), 2, None), (2, (0,0,2), 1, None),
                                        (2, (0,1,2), 2, 32)):
        packet = MatroidPermissionPrint.from_columns(dim, columns, cutoff, names=names)
        physical = clause_catalogue(packet.n)
        index = {row: i for i,row in enumerate(physical)}
        fixed = tuple(map(canonical, (*packet.base, *packet.filler_rows())))
        optional = tuple(map(canonical, packet.options))
        assert len(set(fixed+optional)) == len(fixed)+len(optional)
        base = bytearray([1])*len(physical)
        for row in fixed:
            base[index[row]] = 0
        _, all_vectors = false_polynomials(packet.n, physical)
        for absence in range(1 << len(columns)):
            raw = base.copy()
            for j,row in enumerate(optional):
                raw[index[row]] = (absence >> j) & 1
            required = [i for i,v in enumerate(raw) if v == 0]
            rank = rank_of(all_vectors[i] for i in required)
            # Independent source-column rank via the whole additive span.
            span = {0}
            for j,column in enumerate(columns):
                if not absence >> j & 1:
                    span |= {v ^ column for v in span}
            old_rank = len(span).bit_length()-1
            assert rank == packet.base_rank+packet.fill_count+old_rank
            assert packet.first_bit(rank) == (old_rank < cutoff)
            assert all(row_holds(physical[i], 0) for i in required)
            assert set(packet.selected_rows(absence)) == {
                row for j,row in enumerate(packet.options) if not absence >> j & 1}
            zero_rows += len(required)
            coordinates += len(raw)
            comparisons += 1
        # The pre-filler system must extend every original free word.
        for old in range(1 << dim):
            word = sum(((form & old).bit_count()%2) << (v-1)
                       for v,form in enumerate(packet.forms) if v)
            assert all(row_holds(row, word) for row in packet.base)
            assert all(row_holds(row, word) == ((column & old).bit_count()%2 == 0)
                       for row,column in zip(packet.options, columns))

    packet = MatroidPermissionPrint.from_columns(2, [1,1])
    _, vectors = false_polynomials(packet.n, (*packet.gates, *packet.options))
    stripped_gain = rank_of(vectors)-rank_of(vectors[:-2])
    _, vectors = false_polynomials(packet.n, (*packet.base, *packet.options))
    assert stripped_gain == 2 and rank_of(vectors)-rank_of(vectors[:-2]) == 1
    return comparisons, coordinates, zero_rows, stripped_gain


def reduce_vector(value, basis):
    for pivot in sorted(basis, reverse=True):
        if value >> pivot & 1:
            value ^= basis[pivot]
    return value


def parity_systems():
    """Use both ordered triples, repeated sites and both right-hand sides on two names."""
    equations = [(i,j,k,b) for i,j,k in product(range(2), repeat=3) for b in range(2)]
    columns = [(1 << i) ^ (1 << j) ^ (1 << k) ^ (b << 2) for i,j,k,b in equations]
    packet = MatroidPermissionPrint.from_columns(3, columns)
    fixed = (*packet.base, *packet.filler_rows())
    terms, vectors = false_polynomials(packet.n, (*fixed, *packet.options))
    basis = {}
    for vector in vectors[:len(fixed)]:
        remainder = reduce_vector(vector, basis)
        if remainder:
            basis[remainder.bit_length()-1] = remainder
    target = reduce_vector(1 << terms.index((3,)), basis)
    options = [reduce_vector(vector, basis) for vector in vectors[len(fixed):]]
    assert target and all(row_holds(row, 0) for row in (*fixed, *packet.options))
    failing = [sum(((((x >> i) ^ (x >> j) ^ (x >> k)) & 1) != b) << e
                   for e,(i,j,k,b) in enumerate(equations)) for x in range(4)]
    impossible = 0
    for mask in range(1 << len(equations)):
        selected = [v for e,v in enumerate(options) if mask >> e & 1]
        in_span = rank_of(selected) == rank_of([target, *selected])
        assert in_span == all(mask & failed for failed in failing)
        impossible += in_span
    return 1 << len(equations), impossible


def field_evaluations():
    rng = Random(68873)
    entries = original_rows = 0
    sizes = []
    for bits, count, length in ((1,1,2), (2,2,3), (2,3,4), (3,4,7),
                                (4,7,13), (5,10,32), (6,11,57)):
        field = EvaluationField(bits)
        program, outputs = reed_solomon_program(field, count, length)
        forms = tuple(program.values[v] for v in outputs)
        for site in range(length):
            for coefficient in range(count):
                for i in range(bits):
                    old = 1 << (coefficient*bits+i)
                    symbol = sum(int(bool(v & old)) << j for j,v in
                                 enumerate(forms[site*bits:(site+1)*bits]))
                    assert symbol == field.multiply(1 << i, field.power(site, coefficient))
                    entries += bits
        words = range(1 << (count*bits)) if count*bits <= 8 else [
            0, *[rng.getrandbits(count*bits) for _ in range(8)]]
        for word in words:
            coefficients = [(word >> (bits*j)) & (field.size-1) for j in range(count)]
            raw = sum(((f & word).bit_count()%2) << (v-1)
                      for v,f in enumerate(program.values) if v)
            assert all(row_holds(row, raw) for row in program.rows)
            original_rows += len(program.rows)
            for site in range(length):
                value = 0
                for c in reversed(coefficients):
                    value = field.multiply(value, site) ^ c
                encoded = sum(((forms[site*bits+j] & word).bit_count()%2) << j for j in range(bits))
                assert value == encoded
        if bits <= 3:
            packet = MatroidPermissionPrint(program, outputs)
            assert packet.columns == forms
        sizes.append((field.size, count, length, len(forms)))
    return entries, original_rows, sizes


if __name__ == "__main__":
    print("full cube (projections, coordinates, zero-word clause scores, stripped rank gain)",
          physical_projections())
    print("fixed query on ordered 3-XOR inputs (systems, inconsistent)", parity_systems())
    print("binary evaluation (matrix entries, raw XOR clause scores, field examples)", field_evaluations())
