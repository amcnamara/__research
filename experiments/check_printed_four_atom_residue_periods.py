"""Realize binary four-atom residue tables on signed quaternary addition cycles."""

from collections import Counter
from itertools import product
from random import Random

from check_boolean_formulas_in_one_quaternary_tree import native_scores, score
from recovering_quaternary_addition_from_signed_packets import DIGITS, signed_packet
from solving_one_quaternary_tree_with_shared_leaf_labels import AlignedForestLaw


# Their digitwise sum is two at digit three and zero at the other digits.
SPIKE = (DIGITS, (0, 1, 3, 2), (0, 2, 3, 1))
NEGATE = (0, 3, 2, 1)
LOW_BIT = (DIGITS, DIGITS, (0, 2, 1, 3))


def native_cycle_print(width, pairs, *, low_bits=False):
    """Return signed rows, register bit names and carry-register indices by coordinate.

    Label j contributes 0, 0, 2*a or 2*b according to its raw digit, where
    the bits of pairs[j] = (a,b) are the coordinates. With low_bits=True,
    the next width registers contribute (0,0,1,1) in their respective
    coordinates. These are followed by the two shared spacers, then the
    carry registers in cycle order. Both spacers and one carry digit per
    coordinate are free on every feasible fiber.
    """
    pairs = tuple(pairs)
    if type(width) is not int or width < 1:
        raise ValueError("width must be a positive integer")
    if any(type(mask) is not int or not 0 <= mask < 1 << width
           for pair in pairs for mask in pair) or any(len(pair) != 2 for pair in pairs):
        raise ValueError("expected pairs of bit masks in the declared width")
    spacer_start = len(pairs) + (width if low_bits else 0)
    spacer = ((spacer_start, DIGITS), (spacer_start+1, DIGITS),
              (spacer_start, NEGATE), (spacer_start+1, NEGATE))
    components = []
    for coordinate in range(width):
        ports = []
        for label, (a, b) in enumerate(pairs):
            for digit, mask in ((2, a), (3, b)):
                if (mask >> coordinate) & 1:
                    for frame in SPIKE:
                        # Move the distinguished input digit to the desired site.
                        table = tuple(frame[value ^ (digit ^ 3)] for value in DIGITS)
                        ports.append((label, table))
                        ports.extend(spacer)
            if coordinate == 0 and not (a or b):
                for _ in DIGITS:
                    ports.append((label, DIGITS))
                    ports.extend(spacer)
        if low_bits:
            for frame in LOW_BIT:
                ports.append((len(pairs)+coordinate, frame))
                ports.extend(spacer)
        components.append(ports or list(spacer)*2)

    count = spacer_start + 2
    carries = []
    for ports in components:
        carries.append(tuple(range(count, count+len(ports))))
        count += len(ports)
    registers = tuple((2*i+1, 2*i+2) for i in range(count))
    # Encode frames using just three local registers to keep generation linear.
    last = 2*count
    rows = []
    for cycle, ports in zip(carries, components):
        for j, (label, frame) in enumerate(ports):
            local = tuple(registers[v] for v in (cycle[j-1], label, cycle[j]))
            (_, group), last = signed_packet(local, (0, 1, 2), (DIGITS, frame, DIGITS), last)
            rows.extend(group)
    return tuple(rows), registers, tuple(carries)


def check_fixture(width, pairs, uniform, *, low_bits=False):
    rows, registers, carries = native_cycle_print(width, pairs, low_bits=low_bits)
    rng = Random(157 + len(pairs))
    shuffled = [tuple(rng.sample(row, 3)) for row in rows]
    rng.shuffle(shuffled)
    law = AlignedForestLaw(shuffled)
    assert len(law.roots) == width and not law.padding
    label_index = {frozenset(reg): i for i, reg in enumerate(registers)}
    owner = {carry: axis for axis, cycle in enumerate(carries) for carry in cycle}
    axes = []
    for root in law.roots:
        original = [label_index[frozenset(law.registers[e])] for e in law.tables[root].ports]
        axes.append(next(owner[e] for e in original if e in owner))
    assert sorted(axes) == list(range(width))
    slopes = [{1, -1} for _ in range(width)]
    for edge, vectors in zip(law.free, law.contributions):
        reg = law.registers[edge]
        label = label_index[frozenset(reg)]
        for digit, value in enumerate(vectors):
            raw = digit if reg == registers[label] else ((digit & 1) << 1) + (digit >> 1)
            expected = [0]*width
            if label < len(pairs):
                a, b = pairs[label]
                mask = (0, 0, a, b)[raw]
                expected = [2*((mask >> i) & 1) for i in range(width)]
            elif low_bits and label < len(pairs)+width:
                expected[label-len(pairs)] = raw >> 1
            for x, y, axis in zip(value, vectors[0], axes):
                slopes[axis] = {s for s in slopes[axis] if (x-y-s*expected[axis]) % 4 == 0}
                assert slopes[axis]

    distribution = Counter()
    for word in product(DIGITS, repeat=len(pairs)):
        value = 0
        for digit, (a, b) in zip(word, pairs):
            value ^= (0, 0, a, b)[digit]
        distribution[value] += 1
    assert (len(distribution) == 1 << width and len(set(distribution.values())) == 1) == uniform
    if low_bits:
        full = Counter()
        for high, weight in distribution.items():
            for digits in product(DIGITS, repeat=width):
                full[tuple(2*((high >> i) & 1)+(d >> 1) for i, d in enumerate(digits))] += weight
        recovered = Counter({(0,)*width: 1})
        for edge, vectors in zip(law.free, law.contributions):
            if label_index[frozenset(law.registers[edge])] >= len(pairs)+width:
                continue
            updated = Counter()
            for state, weight in recovered.items():
                for vector in vectors:
                    out = list(state)
                    for x, y, axis in zip(vector, vectors[0], axes):
                        slope, = slopes[axis]
                        out[axis] = (out[axis]+slope*(x-y)) % 4
                    updated[tuple(out)] += weight
            recovered = updated
        assert recovered == full
        assert (len(full) == 4**width and len(set(full.values())) == 1) == uniform
        expected_zero = full[(0,)*width]
    else:
        expected_zero = distribution[0]
    assert law.count == expected_zero * 4**(width+2)
    ranks = {0, law.count-1, *(rng.randrange(law.count) for _ in range(8))}
    for rank in ranks:
        restored = law.unrank(rank)
        assert score(rows, restored, law.names) == 0
        residue = 0
        for label, (a, b) in enumerate(pairs):
            residue ^= (0, 0, a, b)[(restored >> (2*label)) & 3]
        assert residue == 0
        if low_bits:
            assert all((restored >> (2*(len(pairs)+i))) & 2 == 0 for i in range(width))
    physical = native_scores(rows, restored, 0)
    return len(rows), len(ranks)*len(rows), physical, law.count


if __name__ == "__main__":
    assert tuple(sum(frame[d] for frame in SPIKE) % 4 for d in DIGITS) == (0, 0, 0, 2)
    assert tuple(sum(frame[d] for frame in LOW_BIT) % 4 for d in DIGITS) == (0, 0, 1, 1)
    print("single nonuniform table", check_fixture(2, [(1, 2)], False), flush=True)
    print("three uniformly convolving tables", check_fixture(2, [(1, 2), (1, 3), (2, 3)], True), flush=True)
    print("silent label and unconstrained coordinate", check_fixture(2, [(0, 0), (1, 1)], False), flush=True)
    for width in (4, 6):
        pairs = [(1 << i, (1 << i) ^ (1 << ((i+1) % width))) for i in range(width)]
        pairs.append((1, 1 << (width//2)))
        print("cycle with antipodal exclusion", width, check_fixture(width, pairs, True), flush=True)
    for pairs, uniform in (([(1, 2)], False), ([(1, 2), (1, 3), (2, 3)], True)):
        print("full Z4-square residue table", uniform,
              check_fixture(2, pairs, uniform, low_bits=True), flush=True)
