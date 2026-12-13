"""Read the two incident point tables after erasing all lines meeting a set."""

from fractions import Fraction as F
from itertools import product

from decode_affine_prism_by_all_incident_lines import AffineDecoder, soft_thresholds
from deterministic_tensor_lists_for_affine_prism_votes import BASE, TARGET, BinaryLists
from field_anchors_for_incident_prism_lists import FieldAnchors
from majority_on_uniform_reached_regular_syndromes import Evaluation
from near_uniform_protected_syndromes_by_affine_sampling import symbol

from verifying_a_public_pair_without_a_supplied_lift import split


def touched_chains(affine, points):
    """Split only nonzero final masks on lines which meet the guessed point set."""
    q = affine.field.q
    return {i*q*q + h for i, line in enumerate(affine.lines())
            if any(j in points for j in line) for h in range(q*q) if h % q}


def first_address(model, affine, points):
    """Public operation, with no normalized representative as an argument."""
    if model.c.size != affine.width:
        raise ValueError("layout width")
    x = split(model, touched_chains(affine, points))
    return bytearray(x[i] ^ x[j] ^ x[k] for i, j, k in model.rows())


def validate(affine, decoder, actual, reference, points):
    erased = touched_chains(affine, points)
    word = affine.encode(actual)
    incoming = tuple(None if j in erased else b for j, b in enumerate(word))
    guesses = affine.incident(incoming)
    row = next(soft_thresholds(guesses))
    assert row == tuple(None if j in points else b for j, b in enumerate(actual))
    size = sum(incoming[j] is None for j in range(affine.width))
    assert size == len(erased)
    assert all(j not in erased for j in range(0, affine.width, affine.field.q))
    tables = set(decoder.proposals(row))
    assert reference in tables
    return len(tables)


def controls():
    a = AffineDecoder.printed(4, 2, 2, 2)
    forms = [a.field.form(x, h, 2) for x, h in product(range(4), repeat=2)]
    dec = FieldAnchors(a, BinaryLists(Evaluation(4, a.field.modulus, 2), 1), forms, 2, 3)

    def square(mask):
        terms = {(i,j) for i in range(2) for j in range(i,2) if mask>>i & mask>>j & 1}
        return tuple(symbol(a.field, 2, terms, x) for x in a.points)

    for m in (1, 2, 3):
        w, h = square(m), square(m % 3 + 1)
        support = {i for i, x in enumerate(w) if x}
        broad = {i for i in range(64) if (forms[i//4] & m).bit_count() & 1}
        assert support <= broad
        sizes = []
        for points in (support, broad, broad - {min(support)},
                       support | {min(set(range(64))-support)}):
            for actual in (h, tuple(x ^ y for x, y in zip(h, w))):
                sizes.append(validate(a, dec, actual, h, points))
        print("selector, positions, prefix cover, proposals", m, len(support), len(broad), sizes)

    limit = F(31, 32)*2*TARGET*BASE**18
    genuine = F(1, 2**19)
    assert F(123, 100)*genuine < limit
    assert (2*TARGET - BASE) == F(45, 128) < F(43, 100)
    print("order twenty, genuine, limit, scalar slice", *map(float, (genuine, limit, 2*TARGET-BASE)))


if __name__ == "__main__":
    controls()
