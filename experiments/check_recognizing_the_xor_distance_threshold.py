"""Calibrate general binary minimum distance to one fixed physical Fourier test."""

from dataclasses import dataclass
from fractions import Fraction as F
from math import prod
from random import Random

from affine_physical_xor_path import AffineSystem
from binary_column_base_packing import LinearBasis, set_bits


def xor_rows(rows, coefficients):
    out = 0
    for index in set_bits(coefficients):
        out ^= rows[index]
    return out


def minimum_distance(rows):
    """Direct independent control, visiting every nonzero combination in Gray order."""
    word = 0
    distance = max(row.bit_length() for row in rows)
    for i in range(1, 1 << len(rows)):
        word ^= rows[(i & -i).bit_length()-1]
        distance = min(distance, word.bit_count())
    return distance


@dataclass(frozen=True)
class Calibrated:
    repetition: int
    block_size: int
    width: int
    anchor: int
    rows: tuple


def calibrated_observations(source, width, threshold, eta):
    """Return a connected homogeneous matrix. Fixed eta is part of the reduction."""
    if not 0 < eta < 1 or not 2 <= threshold <= width or not source:
        raise ValueError("expected a nontrivial distance threshold and a fixed bias in (0,1)")
    used = 0
    span = LinearBasis()
    for j, row in enumerate(source):
        if not 0 < row < 1 << width or not span.insert(row, j):
            raise ValueError("input rows must be independent")
        used |= row
    if used != (1 << width)-1:
        raise ValueError("delete unused source coordinates before calibration")
    eta = F(eta)
    repetition = 2*(width+1)
    while True:
        half_bias = eta**(repetition//2)
        midpoint = repetition*threshold-repetition//2
        # Smallest R with (2^R-1) eta^midpoint > 1.
        inverse = (eta.denominator**midpoint)//(eta.numerator**midpoint)
        rank = (inverse+1).bit_length()
        if 3*half_bias <= F(1, 1 << width) and 4*(rank+1)**2*half_bias**2 <= 1:
            break
        repetition *= 2
    assert rank > len(source)
    block = repetition*width
    pattern = (1 << repetition)-1
    rows = [sum(pattern << (j*repetition) for j in set_bits(row)) for row in source]
    anchor = len(source)
    private_count = rank-anchor
    private_pattern = (1 << block)-1
    rows.extend(private_pattern << (j*block) for j in range(1, private_count+1))
    shared = rows[anchor]
    mixed = tuple(row if j == anchor else row ^ shared for j, row in enumerate(rows))
    return Calibrated(repetition, block, (private_count+1)*block, anchor, mixed)


def check_one(source, n, threshold, eta, rng, check_banks=False):
    calibrated = calibrated_observations(source, n, threshold, eta)
    rows, s, w = calibrated.rows, calibrated.repetition, calibrated.block_size
    rank = len(rows)
    anchor = 1 << calibrated.anchor
    assert all(row & (1 << w) for row in rows)
    used = 0
    for row in rows:
        used |= row
    assert used.bit_count() == used.bit_length() == calibrated.width
    old_distance = minimum_distance(source)
    distance = s*old_distance
    multiplier = ((1 << rank)-1)*eta**distance
    assert (multiplier <= 1) == (old_distance >= threshold)
    assert multiplier <= F(1, 1 << n) or multiplier > (1 << n)
    mid = s*threshold-s//2
    assert ((1 << (rank-1))-1)*eta**mid <= 1 < ((1 << rank)-1)*eta**mid <= 3
    assert 4*(rank+1)**2*eta**s <= 1
    for old in range(1 << len(source)):
        for private in (0, 1, rng.getrandbits(rank-len(source))):
            coefficients = old | (private << len(source))
            if (coefficients & ~anchor).bit_count() % 2:
                coefficients ^= anchor
            actual = xor_rows(rows, coefficients)
            assert actual.bit_count() == s*xor_rows(source, old).bit_count()+w*private.bit_count()
    if check_banks:
        system = AffineSystem(calibrated.width, [(row, 0) for row in rows], {})
        assert system.rank == rank and len(system.columns) == calibrated.width
        assert all(len(bank) >= s for bank in system.banks)
        x = eta**s
        assert ((1-x)/(1+x))**rank >= F(225, 256)
        assert prod((1-eta**len(b))/(1+eta**len(b)) for b in system.banks) >= F(225, 256)
    return calibrated, multiplier


def controls():
    rng = Random(771388)
    fixtures = ((3,), (1, 2))
    total_words = 0
    for rows in fixtures:
        data, _ = check_one(rows, 2, 2, F(1, 2), rng, True)
        assert len(data.rows) == 19
        assert minimum_distance(data.rows) == data.repetition*minimum_distance(rows)
        total_words += (1 << len(data.rows))-1
    matched = []
    for rows in ((3, 12), (1, 14)):
        data, g = check_one(rows, 4, 2, F(1, 2), rng, True)
        matched.append((len(data.rows), data.width, data.repetition, g))
    assert matched[0][:3] == matched[1][:3] == (31, 2400, 20)
    assert matched[0][3] == F((1 << 31)-1, 1 << 40)
    assert matched[1][3] == F((1 << 31)-1, 1 << 20)
    yes = no = 0
    for n in range(2, 8):
        for eta in (F(1, 4), F(1, 2), F(2, 3), F(4, 5)):
            for _ in range(6):
                dim = rng.randrange(1, min(n, 4)+1)
                # Systematic input with no unused columns and possibly repeated columns.
                columns = [1 << j for j in range(dim)]+rng.choices(range(1, 1 << dim), k=n-dim)
                source = [sum(((c >> j) & 1) << i for i, c in enumerate(columns)) for j in range(dim)]
                threshold = rng.randrange(2, n+1)
                _, g = check_one(source, n, threshold, eta, rng)
                yes += g <= 1
                no += g > 1
    return total_words, matched, (yes, no)


if __name__ == '__main__':
    count, pair, decisions = controls()
    print('Calibrated dual words explicitly weighted:', count)
    print('Equal-size connected controls (rank, width, copies, exact multiplier):', pair)
    print('Additional calibrated threshold decisions (accept, fail):', decisions)
