"""Audit the named gates of two 16-bit parity circuits on both complete parity fibers."""

from collections import Counter
from itertools import product

import numpy as np


WIDTH = 16
WORDS = np.arange(1 << WIDTH, dtype=np.int32)
WEIGHT = np.array([i.bit_count() for i in range(1 << WIDTH)], dtype=np.int16)
FULL = (1 << (1 << WIDTH))-1


def packed(column):
    return int.from_bytes(np.packbits(column, bitorder="little").tobytes(), "little")


class Circuit:
    def __init__(self):
        self.values = [packed((WORDS >> i) & 1) for i in range(WIDTH)]
        self.gates = []

    def gate(self, operation, a, b, tag):
        u, v = self.values[a], self.values[b]
        if operation == "AND":
            result = u & v
        elif operation == "OR":
            result = u | v
        elif operation == "NAND":
            result = FULL ^ (u & v)
        elif operation == "XOR":
            result = u ^ v
        else:
            raise ValueError("unknown two-input operation")
        node = len(self.values)
        self.gates.append((operation, a, b, tag))
        self.values.append(result)
        return node

    def fold(self, operation, nodes, tag):
        root, *others = nodes
        for other in others:
            root = self.gate(operation, root, other, tag)
        return root


def one_sided():
    circuit = Circuit()
    complement = [circuit.gate("NAND", i, i, "block-DNF") for i in range(WIDTH)]
    blocks = []
    for start in range(0, WIDTH, 4):
        tests = []
        for prefix in range(4):
            # Prefix 4 duplicates prefix 0, since complement preserves weight 2.
            shift = (1 << prefix)-1
            terms = []
            for pattern in range(16):
                if (pattern ^ shift).bit_count() == 2:
                    literals = [start+i if (pattern >> i) & 1 else complement[start+i] for i in range(4)]
                    terms.append(circuit.fold("AND", literals, "block-DNF"))
            test = circuit.fold("OR", terms, "block-DNF")
            counts = WEIGHT[((WORDS >> start) & 15) ^ shift]
            assert circuit.values[test] == packed((1-(counts-2)**2) % 3)
            tests.append(test)
        blocks.append(tests)

    half = []
    for j in (0, 2):
        half.append({(a, b): circuit.gate("AND", blocks[j][a], blocks[j+1][b], "two tests")
                     for a, b in product(range(4), repeat=2)})
    flags = [circuit.gate("AND", left, right, "four tests")
             for (a, b), left in half[0].items() for (c, d), right in half[1].items()
             if (a+b+c+d) % 2]
    answer = circuit.fold("OR", flags, "flag union")
    assert circuit.values[answer] == packed(WEIGHT % 2)
    return circuit, [i for block in blocks for i in block], flags


def two_sided():
    circuit = Circuit()
    chunks = [circuit.fold("XOR", range(a, b), "within chunk") for a, b in ((0, 6), (6, 11), (11, 16))]
    result = circuit.fold("XOR", chunks, "join chunks")
    assert circuit.values[result] == packed(WEIGHT % 2)
    return circuit


def walsh(values):
    coefficients = values.astype(np.int32)
    step = 1
    while step < len(coefficients):
        rows = coefficients.reshape(-1, 2*step)
        left, right = rows[:, :step].copy(), rows[:, step:].copy()
        rows[:, :step], rows[:, step:] = left+right, left-right
        step *= 2
    return coefficients


def fiber_degrees(bits, prime):
    low = WORDS[:1 << (WIDTH-1)]
    # Each character on a fiber has two full-cube representatives, indexed
    # by a mask and its 16-bit complement. The smaller weight is attainable.
    degrees = np.minimum(WEIGHT[low], WIDTH-WEIGHT[low])
    column = np.unpackbits(np.frombuffer(bits.to_bytes((1 << WIDTH)//8, "little"), dtype=np.uint8),
                           bitorder="little")
    records = []
    for side in (0, 1):
        high = ((WEIGHT[low] % 2) ^ side).astype(np.int32)
        spectrum = walsh(column[low + (high << (WIDTH-1))])
        nonzero = np.flatnonzero(spectrum % prime if prime else spectrum)
        if len(nonzero):
            mask = int(nonzero[np.argmax(degrees[nonzero])])
            records.append((int(degrees[mask]), mask, int(spectrum[mask])))
        else:
            records.append((0, 0, 0))
    return records


def audit():
    one, tests, flags = one_sided()
    # Repeated DNF subformulas can have identical truth columns.
    distinct = {bits: fiber_degrees(bits, 3) for bits in set(one.values)}
    hist = Counter()
    for i, bits in enumerate(one.values):
        even, odd = distinct[bits]
        tag = "input" if i < WIDTH else one.gates[i-WIDTH][-1]
        hist[tag, even[0], odd[0]] += 1
        assert even[0] <= 4
        if i in tests:
            assert even[0] == odd[0] == 2
        elif tag == "two tests":
            assert even[0] == odd[0] == 4
        elif tag in ("four tests", "flag union"):
            assert even == (0, 0, 0)
        if i in flags:
            assert odd[0] == 8
    odd_witness = distinct[one.values[flags[0]]][1]
    degree, mask, coefficient = odd_witness
    assert degree == 8 and coefficient % 3 != 0
    two = two_sided()
    real_degrees = [fiber_degrees(bits, None) for bits in two.values]
    assert max(record[side][0] for record in real_degrees for side in (0, 1)) == 6
    assert all(a[0] == b[0] for a, b in real_degrees)
    return len(one.gates), dict(sorted(hist.items())), odd_witness, len(two.gates), [a[0] for a, _ in real_degrees[WIDTH:]]


if __name__ == "__main__":
    size, degrees, witness, xor_size, xor_degrees = audit()
    print("F3 gate count, tags and (even, odd) degrees", size, degrees)
    print("odd-fiber witness (degree, Walsh mask, unnormalized integer coefficient)", witness)
    print("real XOR gate count and exact degrees on either fiber", xor_size, xor_degrees)
