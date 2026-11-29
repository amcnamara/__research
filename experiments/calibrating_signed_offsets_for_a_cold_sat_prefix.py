"""Remove a fixed row-mask sign ambiguity using colder circuits or short sixty-site probes."""

from fractions import Fraction
from itertools import islice

from overlapping_matching_error_patches import dependencies, indices


def _majority(draw, prior, marked, weight, rng, reads):
    ones = sum(draw(prior, marked, weight, rng) for _ in range(reads))
    return int(2*ones > reads)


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
        observed = _majority(draw, earlier, masks[last], circuit_weight, rng, reads)
        known = sum(bit for _, bit in earlier) % 2
        corrections |= (observed ^ known) << last

    prior = [(masks[j], records[j][1] ^ ((corrections >> j) & 1))
             for j in indices(members ^ mark_bit)]
    return draw(prior, marked, weight, rng) ^ int(bool(corrections & mark_bit))


def fixed_weight_corrected_prefix_bit(records, marked, draw, rng, failure_bits=10):
    """Use the original 1/256 weight on independent constructed 60-site mask lists.

    The callable must keep the same unknown sign class on the original and auxiliary
    mask names. Each calibration uses at most 62 earlier masks and no new site names.
    """
    records = tuple(records)
    if marked <= 0 or marked.bit_count() != 60 or failure_bits < 1:
        raise ValueError("expected a sixty-site unsigned mask and positive confidence")
    if any(row <= 0 or row.bit_count() != 60 or bit not in (0, 1) for row, bit in records):
        raise ValueError("each signed row needs sixty distinct sites")
    weight = Fraction(1, 256)
    target_masks = dict.fromkeys([row for row, _ in records] + [marked])
    universe = 0
    for row in target_masks:
        universe |= row
    if universe.bit_count() == 60:
        return draw(records, marked, weight, rng)
    relations = dependencies([row for row, _ in records] + [marked])
    if not relations or not relations[-1] & (1 << len(records)):
        return rng.randrange(2)

    anchor_indices = list(islice(indices(universe), 61))
    anchors = sum(1 << i for i in anchor_indices)
    p, q = (1 << i for i in anchor_indices[-2:])
    common = anchors ^ p ^ q

    def reference(bit):
        return anchors ^ bit if bit & common else common | bit

    reads = 1 + 16 * (failure_bits + len(target_masks).bit_length())
    special = reference(p)
    calibration = [(reference(1 << i), 0) for i in anchor_indices if (1 << i) != p]
    syndrome = _majority(draw, calibration, special, weight, rng, reads)
    corrections = {reference(1 << i): 0 for i in indices(universe)}
    corrections[special] = syndrome
    for row in target_masks:
        if row in corrections:
            continue
        chosen = row
        if (row & common).bit_count() % 2:
            chosen ^= p ^ q
        if (chosen ^ anchors).bit_count() < chosen.bit_count():
            chosen ^= anchors
        calibration = [(reference(1 << i), 0) for i in indices(chosen)]
        measured = _majority(draw, calibration, row, weight, rng, reads)
        corrections[row] = measured ^ (syndrome if chosen & p else 0)
    prior = [(row, bit ^ corrections[row]) for row, bit in records]
    return draw(prior, marked, weight, rng) ^ corrections[marked]
