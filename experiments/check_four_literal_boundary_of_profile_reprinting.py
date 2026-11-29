"""Literal five-bin profiles and the constant-intersection four-set obstruction."""

from collections import Counter
from itertools import combinations
from random import Random

from check_ordinary_clauses_on_signed_carry_orbits import corner_row
from equality_sign_queries import rank


def mask(sites):
    return sum(1 << i for i in sites)


def paired_directions(t):
    """Take the first pair as the reference for the t-1 independent parities."""
    return [0] + [3 ^ (3 << (2*i)) for i in range(1, t)]


def literal_print(directions, shift=0, weighted=False):
    rows = []
    coefficients = Counter()
    for i, j in combinations(range(len(directions)), 2):
        h = directions[i] ^ directions[j]
        sites = [k+1 for k in range(h.bit_length()) if h >> k & 1]
        assert len(sites) == 4
        parity = ((i*j + j) + (h & shift).bit_count()) % 2
        copies = 1 + ((i+2*j) % 3 if weighted else 0)
        for corner in range(16):
            if corner.bit_count() % 2 != parity:
                rows.extend([corner_row(sites, corner)] * copies)
        # Fourth signed moment: at zero each clause contributes its sign.
        coefficients[h] = 8 * copies * (-1 if parity == 0 else 1)
    return rows, coefficients


def row_masks(rows):
    return [(mask(abs(lit)-1 for lit in row),
             mask(-lit-1 for lit in row if lit < 0)) for row in rows]


def literal_profile(masks, word):
    counts = [0]*5
    for sites, negative in masks:
        counts[((word & sites) ^ negative).bit_count()] += 1
    return tuple(counts)


def large_profile():
    rng = Random(514)
    directions = paired_directions(15)
    assert rank(directions) == 14
    coords = list(range(30))
    rng.shuffle(coords)

    def renamed(word):
        return mask(coords[k] for k in range(30) if word >> k & 1)

    shift = rng.getrandbits(30)
    images = list(map(renamed, directions))
    evaluations = 0
    for weighted in (False, True):
        rows, expected = literal_print(directions, weighted=weighted)
        rows2, _ = literal_print(images, shift, weighted)
        assert len(expected) == 105 and len(rows) == len(rows2)
        if not weighted:
            assert len(rows) == 840
        old, new = row_masks(rows), row_masks(rows2)
        actual = Counter()
        for sites, negative in old:
            actual[sites] += (-1)**negative.bit_count()
        assert actual == expected
        words = [0, (1 << 30)-1, *(1 << i for i in range(30))]
        words.extend(rng.getrandbits(30) for _ in range(96))
        for word in words:
            counts = literal_profile(old, word)
            assert literal_profile(new, renamed(word) ^ shift) == counts
            moment = sum(value * (-1)**k for k, value in enumerate(counts))
            assert moment == sum(value * (-1)**(word & h).bit_count()
                                 for h, value in actual.items())
            evaluations += len(old) + len(new)
    return evaluations


def petal_control():
    # Four sets contain the same core. Four fresh points represent every way
    # a candidate four-set can use coordinates outside their ten-point union.
    core = mask((0, 1))
    flowers = [core | mask((2+2*i, 3+2*i)) for i in range(4)]
    candidates = accepted = 0
    for sites in combinations(range(14), 4):
        proposed = mask(sites)
        if all((proposed & old).bit_count() == 2 for old in flowers):
            assert proposed & core == core
            accepted += 1
        candidates += 1
    assert (candidates, accepted) == (1001, 6)
    return candidates, accepted


def small_compression():
    # Three independent four-sets meet in pairs, with only one common point.
    old = paired_directions(4)
    new = [0, mask((0,1,2,3)), mask((0,1,4,5)), mask((0,2,4,6))]
    assert rank(new) == 3 and new[1] & new[2] & new[3] == 1
    before = row_masks(literal_print(old, weighted=True)[0])
    after = row_masks(literal_print(new, weighted=True)[0])
    fibers = Counter()
    for word in range(256):
        image = mask(site for i, site in enumerate((0,1,2,4)) if word >> (2*i) & 1)
        for i, pivot in enumerate((3,5,6), start=1):
            required = ((old[i] & word).bit_count() ^ (new[i] & image).bit_count()) & 1
            image |= required << pivot
        assert literal_profile(before, word) == literal_profile(after, image)
        fibers[image] += 1
    assert len(fibers) == 128 and set(fibers.values()) == {2}
    return len(fibers), sum(fibers.values())


if __name__ == "__main__":
    print("Literal row evaluations on the fifteen-pair profiles", large_profile())
    print("Four-set extension candidates and compatible petals", petal_control())
    print("Seven-bit images and eight-bit original words", small_compression())
