"""Receipt tests for the public-shift obstruction at the two-address verifier.

Use the archived short scalar alphabet and two modes.  The order-twenty
calculation uses exact integer inequalities without instantiating its table.
"""

from fractions import Fraction as F
from itertools import product
from random import Random

import numpy as np

from check_a_majority_of_misleading_prism_syndrome_layers import rows_of, syndrome
from check_field_anchors_on_tied_prism_rows import SmallTable
from decode_affine_prism_by_all_incident_lines import AffineDecoder, soft_thresholds
from deterministic_tensor_lists_for_affine_prism_votes import BinaryLists, BASE, TARGET
from field_anchors_for_incident_prism_lists import FieldAnchors
from majority_on_uniform_reached_regular_syndromes import LinearForms, cost
from near_uniform_protected_syndromes_by_affine_sampling import Field, parameters
from packets_of_translated_protected_sat_syndromes import extended_layout
from regular_three_check_amplification_of_binary_tensor_triples import ExactRegular
from three_sparse_checks_for_affine_prism_disclosure import TernaryLift
from verifying_a_public_pair_without_a_supplied_lift import split, verify_pair, xor


def decoder():
    affine = AffineDecoder(Field(4), 2, 2, SmallTable())
    return FieldAnchors(affine, BinaryLists(LinearForms(4), 1), list(range(4)), 2, 3)


def mask(row):
    return sum(b << i for i, b in enumerate(row))


def build(dec, sign, loose):
    """Eliminate onto the two symmetric column tables W and H, with W normalized."""
    a = dec.affine
    w = a.encode(a.outer.words[0, 2])
    h = a.encode(a.outer.words[1, 2])
    n = len(w)

    def selector(x, y):
        return next(i for i in range(n) if w[i] == x and h[i] == y)

    p, q = selector(1, 0), selector(0, 1)
    groups = {(x, y): [i for i in range(n) if (w[i], h[i]) == (x, y)]
              for x, y in product((0, 1), repeat=2)}
    rows = [1 << i for i in groups[0, 0]]
    for tag in [(1, 0), (0, 1), (1, 1)]:
        idx = groups[tag]
        rows.extend((1 << i) | (1 << j) for i, j in zip(idx, idx[1:]))
    rows.append((1 << p) | (1 << q) | (1 << selector(1, 1)))
    rows.append(1 << p)
    target = 1 << (len(rows)-1)
    mark = (1 << selector(0, 0)) if not sign else 1 << p
    if not loose:
        mark ^= 1 << q
    model = ExactRegular(TernaryLift(n, rows, mark, target), Field(4).triples(n))
    # Two finite circulant lengths. In the loose case the marked functional
    # annihilates H, so there is no odd kernel direction to protect against.
    model = extended_layout(model, 128, F(2, 3)) if loose else extended_layout(
        model, 512, F(sum(h), n))
    return model, w, h


def physical(dec, sign, loose):
    model, w, h = build(dec, sign, loose)
    rows = rows_of(model)

    def image(word):
        return syndrome(rows, np.frombuffer(word, dtype=np.uint8))

    e, odd = model.lift(mask(w)), model.lift(mask(h))
    sigma = image(e)
    assert tuple(i for i, b in enumerate(sigma) if b) == model.ones
    assert len(model.ones) == 2 and not any(image(odd))
    assert e[model.marker] == sign and odd[model.marker] == int(not loose)
    assert sum(w) == 1056 and sum(h) == 1440
    assert model.size == (1769464 if loose else 3144952)
    cells = {i for i, v in enumerate(w) if v}
    clean = split(model, cells)
    choices = [("tie", clean, True)]
    if loose:
        # One equally light subset per chain, no knowledge of W used.
        public = bytearray(model.size)
        for i in range(len(model.triples)):
            b = model.fixed + 3*i*model.k
            public[b:b+24] = bytes([1])*24
        choices.append(("flat", public, False))
    else:
        assert sum(odd) > 2*model.t
        # Leave every active chain one short of a tie. The second
        # arm needs the sweep to reach a nonzero margin cutoff.
        perturbed = bytearray(clean)
        for i, triple in enumerate(model.triples):
            for j, pos in enumerate(triple):
                if pos in cells:
                    perturbed[model.fixed+3*i*model.k+j] = 0
        choices.append(("near-tie", perturbed, True))
    for tag, x, expected in choices:
        y = xor(x, e)
        s = image(x)
        assert xor(s, sigma) == image(y) and max(sum(x), sum(y)) <= model.t
        ok, left, right = verify_pair(model, dec, sigma, s)
        print(model.size, model.t, sign, tag, sum(x), sum(y), left, right, flush=True)
        assert ok == expected
        assert left[1] == "verified"
        if ok:
            assert left[0] ^ right[0] == sign
            if tag == "near-tie":
                assert right[2] > 1
        else:
            assert right[1:] == ("decline", 3)


def iterate(dec):
    """Test translation covariance through both kinds of ties.

    The last form zero is omitted. A common numerical cutoff removes ties
    before a field row is used, including ties in the incident plurality.
    """
    rng = Random(0xCA017)
    a = dec.affine
    t = a.outer
    words = list(t.words.values())
    count = 0
    for _ in range(256):
        r = tuple(rng.choice((None, 0, 1)) for _ in range(16))
        guess, gap = a.line(r)
        for delta in product(range(4), repeat=2):
            obs = tuple(None if v is None else v ^ b for v, b in zip(r, a.encode_row(delta)))
            y, d = a.line(obs)
            assert gap == d
            assert y == (None if guess is None else tuple(x ^ w for x, w in zip(guess, delta)))
            count += 1
    trials = 0
    for _ in range(48):
        origin = rng.choice(words)
        code = a.encode(origin)
        row = tuple(0 if j % 4 == 0 else rng.choice((None, 0, 1))
                    for j in range(len(code)))
        translated = tuple(None if v is None else v ^ w for v, w in zip(row, code))
        left = list(soft_thresholds(a.incident(row)))
        right = list(soft_thresholds(a.incident(translated)))
        for u, v in zip(left, right, strict=True):
            assert tuple(None if x is None else x ^ w for x, w in zip(u, origin)) == v
            trials += 1
    print("line and point translations", count, trials)


def fibers(dec):
    a = dec.affine
    tests = 0
    for row in product((0, 1, None), repeat=4):
        options = dec.binary.errors_and_erasures(row)
        for v in dec.binary.base.words[1:]:
            if v in options:
                active = [i for i, b in enumerate(v) if b]
                assert 7*cost(row, v) <= 12*len(active)
                pivot = active[0]
                assert any(cost((row[i ^ pivot], row[i]), (0, 1)) < 2 for i in active)
            tests += 1
    # For this deterministic class the line bits can depend on the
    # direction, the last field argument and the inner encoding position.
    # They are constant across additive translations of the first form.
    rng = Random(7061)
    tested = 0
    for _ in range(32):
        masks = [[rng.randrange(5) for _ in range(16*16)] for _ in range(4)]
        for cut in range(5):
            row = []
            for (_, z), direction in product(a.points, a.points):
                start = 16*a.index[direction]
                for i in range(16):
                    val = masks[z][start+i]
                    row.append(0 if not i % 4 else (val % 2 if val > cut else None))
            for table in soft_thresholds(a.incident(tuple(row))):
                for z, h in product(range(4), repeat=2):
                    col = tuple(None if y is None else (y & h).bit_count() % 2
                                for y in table[z::4])
                    assert len(set(col)) == 1
                    assert all(not any(v) for v in dec.binary.errors_and_erasures(col))
                tested += 1
    print("binary word checks and stationary cuts", tests, tested)


def constants():
    d, m, q, b = parameters(123, F(1, 100))
    assert (d, m, q, b) == (20, 649, 65536, 65536**80)
    delta = BASE**19
    assert TARGET * BASE**18 == 6*delta/7
    # At least Q/64 incompatible anchor columns. One projected binary
    # discrepancy chosen per such column. Natural log of two < 1.
    assert delta > F(1, 2**20)
    budget = 1 + 161*16 + 43*16 + q + (q//64)*(16+(q//64)**19)
    assert budget < q**20
    assert 2*q**20 < delta*q**39/(64*98*m)
    # Arithmetic for the exponential moment at one seventh.
    assert F(1, 7) - F(1, 98) - F(6, 49) == F(1, 98)
    print("Q, m, binary distance, radius", q, m, float(delta), float(6*delta/7))


if __name__ == "__main__":
    dec = decoder()
    constants()
    iterate(dec)
    fibers(dec)
    for sign, loose in product((0, 1), (True, False)):
        physical(dec, sign, loose)
