"""Scalar loss histograms from literal ternary packets, with pinned old variables."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def coordinate_masks(n):
    word_count = 1 << n
    masks = []
    for i in range(n):
        half = 1 << i
        column = ((1 << half) - 1) << half
        length = 2*half
        while length < word_count:
            column |= column << length
            length *= 2
        masks.append(column)
    return masks, (1 << word_count) - 1


def loss_masks(rows, signing, columns, full):
    """Build bins by adding the four actual forbidden corners of each equation."""
    bins = [full]
    for j, row in enumerate(rows):
        odd = columns[row[0]] ^ columns[row[1]] ^ columns[row[2]]
        sign = (signing >> j) & 1
        failure = 0
        for bits in product(range(2), repeat=3):
            if sum(bits) % 2 == sign:
                continue
            corner = full
            for i, bit in zip(row, bits):
                corner &= columns[i] if bit else full ^ columns[i]
            assert not corner & failure
            failure |= corner
        assert failure == (full ^ odd if sign else odd)
        following = [0]*(len(bins)+1)
        for v, group in enumerate(bins):
            following[v] |= group & (full ^ failure)
            following[v+1] |= group & failure
        bins = following
    assert sum(b.bit_count() for b in bins) == full.bit_count()
    return bins


def pin_mask(indices, values, columns, full):
    mask = full
    for i, val in zip(indices, values):
        mask &= columns[i] if val else full ^ columns[i]
    return mask


def histogram(bins, mask):
    return [(b & mask).bit_count() for b in bins]


def statistical_distance(left, right, weights):
    p = [v*w for v, w in zip(left, weights)]
    q = [v*w for v, w in zip(right, weights)]
    a, b = sum(p), sum(q)
    return F(sum(abs(x*b-y*a) for x, y in zip(p, q)), 2*a*b)


def finite_curve():
    rows = [(a-1, b-1, (a ^ b)-1) for a,b in combinations(range(1, 16), 2) if b < (a ^ b)]
    rows += [(0, 15, 16), (1, 17, 18)]
    n, r = 19, len(rows)
    assert r == 37
    columns, full = coordinate_masks(n)
    signs = (0, 0x7AEA7B96F)
    laws = [loss_masks(rows, s, columns, full) for s in signs]
    hist = [histogram(law, full) for law in laws]
    assert [next(i for i, count in enumerate(h) if count) for h in hist] == [0, 10]
    for h in hist:
        assert sum(h) == 1 << n
        core = list(h)
        for _ in range(2):
            # Each fresh three-bit packet introduces two fair leaves and one fair failure.
            prev = 0
            smaller = []
            for mass in core[:-1]:
                assert mass % 2 == 0
                prev = mass//2-prev
                assert prev >= 0
                smaller.append(prev)
            assert core[-1] == 2*prev
            core = smaller
        assert sum(core) == 1 << 15
    m = 4*r
    p = 5*m+4
    # The common denominator for the cold source sums is 2^(256 r).
    z = [sum(v << (256*(r-j)) for j, v in enumerate(h)) for h in hist]
    assert z[0] > z[1] << (12*m)
    B = 1 << ((18*p+99)//100)
    good_odds = ((1 << (2*p))*z[0] + (1 << (256*r)))
    bad_odds = ((1 << (2*p))*z[1] + (1 << (256*r)))
    common = 1 << (p+256*r)
    assert good_odds > (B*common) << (4*p//5)
    assert (B*bad_odds) << (4*p//5) < common

    weights = [[a**j*b**(r-j) for j in range(r+1)] for a,b in ((1,1),(7,8),(15,16))]
    maximum = [F(0)]*len(weights)
    replies = 0
    for width in range(3):
        for indices in combinations(range(n), width):
            for values in product(range(2), repeat=width):
                mask = pin_mask(indices, values, columns, full)
                left, right = (histogram(law, mask) for law in laws)
                assert sum(left) == sum(right) == 1 << (n-width)
                for j, w in enumerate(weights):
                    tv = statistical_distance(left, right, w)
                    maximum[j] = max(maximum[j], tv)
                    replies += 1
    tests = 0
    for law, signing in zip(laws, signs):
        for j, indices in enumerate(rows):
            for values in product(range(2), repeat=3):
                h = histogram(law, pin_mask(indices, values, columns, full))
                wrong = (sum(values) % 2) ^ ((signing >> j) & 1)
                assert 2*sum(i*x for i, x in enumerate(h)) == sum(h)*(r-1+2*wrong)
                tests += 1
    return replies, tests, maximum, (z[0] // z[1]).bit_length()-1


def fourier_checks():
    rows = [(0,1,2), (0,3,4), (1,3,5), (2,4,5), (0,6,7)]
    n, r = 8, len(rows)
    columns, full = coordinate_masks(n)
    row_masks = [sum(1 << i for i in edge) for edge in rows]
    tests = 0
    for signing in (0, 3, 21):
        bins = loss_masks(rows, signing, columns, full)
        for width in range(3):
            for pinned in combinations(range(n), width):
                positions = sum(1 << i for i in pinned)
                for values in product(range(2), repeat=width):
                    word = sum(v << i for i, v in zip(pinned, values))
                    h = histogram(bins, pin_mask(pinned, values, columns, full))
                    for a,b in ((7,8),(-1,3),(-1,1)):
                        dual = 0
                        for subset in range(1 << r):
                            support = 0
                            for j, row in enumerate(row_masks):
                                if subset >> j & 1:
                                    support ^= row
                            if support & ~positions:
                                continue
                            phase = (signing & subset).bit_count() + (support & word).bit_count()
                            size = subset.bit_count()
                            dual += (-1)**phase*(b+a)**(r-size)*(b-a)**size
                        native = sum(v*a**j*b**(r-j) for j,v in enumerate(h))
                        assert dual*sum(h) == native*(1 << r)
                        tests += 1
    return tests


def analytic_constants():
    t, a, d = F(67, 1000), F(1, 28), F(1, 8192)
    assert 24**3*d/(F(8,3)*(1-d)**3) < F(16,25)
    assert t*t*24**3*a/(F(8,3)*(1-a)**3) < 1
    assert (1+t)**8*(1+(1-2*a)**24) < 2
    assert 4*t < 1
    assert (F(1,8)+F(1,4096))/(F(15,8)-F(1,4096)) < t
    assert 9**18 * 23**46 > 2**265
    # Exact one-group occupancy count, permitting two exceptional bins.
    for degrees, groups in ((2,4), (3,3), (4,3)):
        m = degrees*groups
        for count in range(m+1):
            good = sum(sum(sum(x//degrees == j for x in s) % 2 for j in range(groups)) <= 2
                       for s in combinations(range(m), count))
            even = [comb(degrees,j) if j%2 == 0 else 0 for j in range(degrees+1)]
            odd = [comb(degrees,j) if j%2 else 0 for j in range(degrees+1)]
            coefficient = 0
            for counts in product(range(degrees+1), repeat=groups):
                if sum(counts) != count or sum(c%2 for c in counts) > 2:
                    continue
                weight = 1
                for c in counts:
                    weight *= (odd if c%2 else even)[c]
                coefficient += weight
            assert good == coefficient


if __name__ == "__main__":
    analytic_constants()
    print("Pinned Fourier identities:", fourier_checks())
    replies, tests, maximum, gap = finite_curve()
    print("Warm scalar laws and three-pin mean tests:", replies, tests)
    print("Fixture maximum TV at weights 1, 7/8, 15/16:", *(float(x) for x in maximum))
    print("Floor of the cold log2 partition separation:", gap)
