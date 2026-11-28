"""Finite lattice and conditional-star checks for warm scalar loss on regular ternary rows."""

from fractions import Fraction as F
from itertools import combinations, product

from scalar_loss_samples_with_local_pins import coordinate_masks, histogram, loss_masks, pin_mask
from uniform_xor_packet_failures import finite_scopes


def regular_parity():
    rows = [tuple(i-1 for i in row) for row in finite_scopes()]
    columns, full = coordinate_masks(15)
    even = 0x5C14312C5CABFC07EB76709163CC97
    tested = 0
    for signing, minimum in ((0, 0), (even, 40), (even ^ 1, 41)):
        law = loss_masks(rows, signing, columns, full)
        assert next(i for i, b in enumerate(law) if b) == minimum
        for width in range(3):
            for sites in combinations(range(15), width):
                for values in product(range(2), repeat=width):
                    hist = histogram(law, pin_mask(sites, values, columns, full))
                    parity = signing.bit_count() % 2
                    assert sum(hist[parity::2]) == 1 << (15-width)
                    assert sum(hist[1-parity::2]) == 0
                    tested += 1
    return tested


def star_conditionals():
    count = good = 0
    # Two four-row stars share their eight exterior variables in different pairings.
    for a, b in ((1,1), (7,8), (15,16)):
        eta = F(a, b)
        for signs in (0, 3, 41, 193):
            exterior = {}
            for assignment in range(256):
                mismatches = []
                for center in range(2):
                    j = 0
                    for i in range(4):
                        x = assignment >> i & 1
                        y = assignment >> (4+(i+center) % 4) & 1
                        j += x ^ y ^ (signs >> (4*center+i) & 1)
                    mismatches.append(j)
                sums = []
                for j in mismatches:
                    left, right = eta**j, eta**(4-j)
                    sums.append(left+right)
                    # Squared modulus at theta = pi/2, where the two cost phases
                    # are opposite exactly when the conditional costs are 1 and 3.
                    if j % 2:
                        amplitude = ((left-right)/(left+right))**2
                        assert amplitude == 1-4*eta**2/(1+eta**2)**2
                        good += 1
                    count += 1
                exterior[assignment] = sums[0]*sums[1]
            mass = sum(exterior.values())
            assert min(exterior.values()) >= mass*eta**8/256
    return count, good


if __name__ == "__main__":
    print("Pinned regular score parities:", regular_parity())
    print("Summed star conditionals and attained squared moduli:", *star_conditionals())
