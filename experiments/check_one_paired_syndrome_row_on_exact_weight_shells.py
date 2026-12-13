"""Exact-weight paired outputs on the two unchanged forty-site matrices."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb

from check_one_row_of_a_paired_syndrome_with_a_known_lift import rank, small


def extend(n, v, radius, odd):
    """Return the two PUBLIC endpoints without a rank or distance calculation."""
    support = [i for i in range(n) if (v >> i) & 1]
    outside = [i for i in range(n) if not (v >> i) & 1]
    assert len(support) % 2 == odd and len(support) <= 2 * radius - odd
    count = (len(support) + odd) // 2
    x = sum(1 << i for i in support[:count] + outside[:radius-count])
    y = x ^ v
    assert (x.bit_count(), y.bit_count()) == (radius, radius-odd)
    return x, y


def fixed(n, j, left, right):
    """Cardinality at one displacement by splitting on and off its support."""
    if (j + left + right) % 2:
        return 0
    i = (j + left - right) // 2
    h = left - i
    if 0 <= i <= j and 0 <= h <= n-j:
        return comb(j, i) * comb(n-j, h)
    return 0


def central():
    tests = 0
    for n in range(8, 161, 8):
        for r in range(1, n//8 + 1):
            for j in range(2*r + 1):
                eps = j % 2
                central_count = fixed(n, j, r, r-eps)
                assert central_count == comb(j, (j+1)//2) * comb(n-j, r-(j+1)//2)
                assert central_count > 0
                assert not fixed(n, j, r, r-1+eps)
                extend(n, (1 << j)-1, r, eps)
                # One possible (support count, outside count) per two radii.
                # No layer within these balls can have more words.
                assert all(fixed(n, j, a, b) <= central_count
                           for a in range(r+1) for b in range(r+1))
                tests += 1
    print("aligned terms and opposite parities", tests)


def forty(yes):
    rows = small(yes)
    cols = [sum(1 << i for i, row in enumerate(rows) if j in row) for j in range(40)]
    assert len(rows) == 40 and all(len(set(row)) == 3 for row in rows)
    assert all(c.bit_count() == 3 for c in cols)

    def syndrome(word):
        z = 0
        while word:
            z ^= cols[(word & -word).bit_length()-1]
            word &= word-1
        return z

    kernel = [0]
    for generator in [4095 << 6, 3 << 20] + ([15 ^ (3 << 18)] if yes else []):
        kernel.extend([x ^ generator for x in kernel])
    assert all(syndrome(x) == 0 for x in kernel)
    assert len(set(kernel)) == 1 << (40 - rank(rows))
    assert min(x.bit_count() for x in kernel if x & 64) == 12

    # Separate counters for different weights even on identical syndromes.
    layers = []
    for w in range(6):
        counts = Counter(syndrome(sum(1 << j for j in idx)) for idx in combinations(range(40), w))
        assert sum(counts.values()) == comb(40, w)
        assert all((s.bit_count() ^ w) & 1 == 0 for s in counts)
        layers.append(counts)

    def row_count(public, left, right):
        shift = syndrome(public)
        # The row vanishes on the shift so the mate gives the same observation.
        assert shift and not shift & 3
        n = nz = mult = multz = second = 0
        for mate, weight in layers[right].items():
            s = shift ^ mate
            if s not in layers[left]:
                continue
            n += 1
            nz += s & 1
            second += (s >> 1) & 1
            price = weight * layers[left][s]
            mult += price
            if s & 1:
                multz += price
        assert second == nz
        assert mult == sum(fixed(40, (public ^ k).bit_count(), left, right) for k in kernel)
        assert n <= mult <= len(kernel)**2 * n
        return nz, n, multz, mult

    expected = {
        (0, 0): (27436, 43962, 33970, 54060),
        (0, 1): (3569, 6115, 4157, 7105),
        (1, 0): (57870, 176750, 82820, 244530),
        (1, 1): (6936, 26679, 10169, 36365),
    }
    for sign in (0, 1):
        public = 15 ^ (sign << 6)
        shift = syndrome(public)
        assert shift.bit_count() % 2 == sign
        assert all((v >> 6) & 1 == sign for k in kernel
                   if (v := k ^ public).bit_count() <= 10)
        for r in range((public.bit_count()+1)//2, 6):
            x, z = extend(40, public, r, sign)
            assert syndrome(x) in layers[r] and syndrome(z) in layers[r-sign]
            assert syndrome(z) == syndrome(x) ^ shift
            result = row_count(public, r, r-sign)
            p = F(*result[:2])
            assert (p + F(1, 10) < F(9, 20) if yes else p - F(1, 10) > F(9, 20))
            assert row_count(public, r, r-1+sign) == (0, 0, 0, 0)
            print("YES, sign, weights, address and word fractions", yes, sign, r, r-sign, result)
        assert result == expected[yes, sign]
    # At positive but skew weights even the named bit can be identical.
    skew = row_count(15, 5, 1)
    assert skew == ((3, 39, 6, 78) if yes else (3, 39, 3, 42))
    print("skew", yes, skew)


if __name__ == "__main__":
    central()
    forty(False)
    forty(True)
