"""Two calls to the archived field verifier on a public syndrome pair.

The control uses the archived shortened field table and literal regular matrix.
The driver uses a known normalized representative to choose test addresses.
The two public calls take neither that representative nor its decomposition.
"""

from fractions import Fraction
from unittest.mock import patch

import numpy as np

import decode_affine_prism_by_all_incident_lines as reader
from check_a_majority_of_misleading_prism_syndrome_layers import rows_of, syndrome
from check_field_anchors_on_tied_prism_rows import SmallTable, layout
from deterministic_tensor_lists_for_affine_prism_votes import BASE, TARGET, BinaryLists
from field_anchors_for_incident_prism_lists import FieldAnchors
from majority_on_uniform_reached_regular_syndromes import LinearForms
from near_uniform_protected_syndromes_by_affine_sampling import Field, parameters


def xor(x, y):
    return bytearray(i ^ j for i, j in zip(x, y, strict=True))


def verify_pair(model, decoder, sigma, s):
    """The two-promise test. Even a zero bit is accepted only on verified status."""
    left = decoder.recover(model, s)
    right = decoder.recover(model, xor(s, sigma))
    return (left[1] == right[1] == "verified"), left, right


def split(model, support):
    """Use half the physical chain at each proposed dense index, no core bits."""
    if model.k % 2:
        raise ValueError("need even chains")
    word = bytearray(model.size)
    for i, triple in enumerate(model.triples):
        for j, pos in enumerate(triple):
            if pos in support:
                b = model.fixed + 3*i*model.k + j
                word[b:b + 3*(model.k//2):3] = bytes([1])*(model.k//2)
    return word


def rates():
    d, m, q, _ = parameters(123, Fraction(1, 100))
    assert (d, m, q) == (20, 649, 65536)
    delta = Fraction(31, 32)*2*TARGET*BASE**(d-2)
    # The rate guarantee only gets better at larger field orders.
    eta = Fraction(m, 2**d)
    tau, lam = reader.proved_rate(delta, m, q)
    assert tau*tau >= 2*(m-1)*delta*(1-tau)
    assert eta < Fraction("0.00070991") < lam < 2*eta
    print("selection, radius, slack", *map(float, (eta, lam, lam-eta)))


def audit(model, decoder, rows, sigma, s):
    """Record actual accepted words without changing the archive's decisions."""
    native = reader.syndrome
    observed = []

    def record(layout, word):
        image = native(layout, word)
        if any(image) or not any(word):
            observed.append((image, bytes(word)))
        return image

    with patch.object(reader, "syndrome", record):
        ok, left, right = verify_pair(model, decoder, sigma, s)
    weights = []
    for address, (bit, status, attempts) in zip((s, xor(s, sigma)), (left, right)):
        assert attempts <= model.k+3
        if status == "verified":
            word = next(w for addr, w in observed if addr == address
                        and sum(w) <= model.t and w[model.marker] == bit)
            assert syndrome(rows, np.frombuffer(word, dtype=np.uint8)) == address
            weights.append(sum(word))
    print("both", ok, left, right, "physical weights", weights)
    return ok, left, right


def main():
    rates()
    a = reader.AffineDecoder(Field(4), 2, 2, SmallTable())
    dec = FieldAnchors(a, BinaryLists(LinearForms(4), 1), list(range(4)), 2, 3)
    odd = a.encode(a.outer.words[1, 2])
    model = layout(odd)
    rows = rows_of(model)
    assert (model.size, model.t) == (3144952, 393119)

    def lift(w):
        return model.lift(sum(bit << i for i, bit in enumerate(w)))

    def image(word):
        return syndrome(rows, np.frombuffer(word, dtype=np.uint8))

    null = lift(odd)
    assert not any(image(null)) and null[model.marker] and sum(null) > 2*model.t
    for beta in (0, 1):
        dense = a.encode(tuple(int(t == 1-beta) for t in range(16)))
        e = lift(dense)
        sigma = image(e)
        assert sum(dense) == 216 and any(sigma) and e[model.marker] == beta
        x = split(model, {i for i, bit in enumerate(dense) if bit})
        y = xor(x, e)
        s = image(x)
        assert image(y) == xor(s, sigma)
        assert max(sum(x), sum(y)) <= model.t
        ok, left, right = audit(model, dec, rows, sigma, s)
        assert ok and left[0] ^ right[0] == beta
    # Same matrix. The two dense possibilities for this coset both
    # exceed the combined budget even before the auxiliary charges.
    heavy = a.encode(a.outer.words[2, 3])
    assert sum(heavy) == sum(xor(heavy, odd)) == 1440
    assert 1440*(model.k + 2*model.c.rep) > 2*model.t
    sigma = image(lift(heavy))
    assert any(sigma)
    ok, left, right = audit(model, dec, rows, sigma, bytearray(model.size))
    assert not ok and left[1] == "verified" and right[1] == "decline"


if __name__ == "__main__":
    main()
