"""Remove a fixed row-mask sign ambiguity in a supplied adjustable-temperature parity reader."""

from fractions import Fraction

from overlapping_matching_error_patches import dependencies, indices


def corrected_prefix_bit(records, marked, draw, rng, failure_bits=10, weight=Fraction(1, 256)):
    """Ask draw(records, unsigned_mask, weight, rng) for independent bits with fixed mask tags.

    On each calibration circuit its probability may differ by 1/16 from the tagged law.
    With probability at least 1-2**(-failure_bits) the final call removes the common
    tag class. That call is made on a signed copy of the earlier records.
    """
    records = tuple(records)
    if marked < 0 or any(row <= 0 or bit not in (0, 1) for row, bit in records):
        raise ValueError("expected signed binary masks and an unsigned query")
    if failure_bits < 1 or weight <= 0:
        raise ValueError("the confidence and row weight must be positive")
    if not marked:
        return 0
    masks = [row for row, _ in records] + [marked]
    mark_bit = 1 << len(records)
    circuits = dependencies(masks)
    if not circuits or not (circuits[-1] & mark_bit):
        return rng.randrange(2)

    # Fundamental circuits connect exactly the rows in each row-matroid component.
    members = mark_bit
    while True:
        previous = members
        for circuit in circuits:
            if circuit & members:
                members |= circuit
        if previous == members:
            break
    active = [circuit for circuit in circuits if circuit & members]
    reads = 1 + 16 * (failure_bits + (len(active)-1).bit_length())
    corrections = 0
    for circuit in active:
        last = circuit.bit_length() - 1
        earlier = [records[j] for j in indices(circuit ^ (1 << last))]
        circuit_weight = Fraction(1, 4 * circuit.bit_count())
        ones = sum(draw(earlier, masks[last], circuit_weight, rng) for _ in range(reads))
        observed = int(2*ones > reads)
        known = sum(bit for _, bit in earlier) % 2
        corrections |= (observed ^ known) << last

    prior = [(masks[j], records[j][1] ^ ((corrections >> j) & 1))
             for j in indices(members ^ mark_bit)]
    return draw(prior, marked, weight, rng) ^ int(bool(corrections & mark_bit))
