"""All paired truth tensors on <= 4 sites, using the exact Grassmann Walsh transform."""
from fractions import Fraction

from paired_grassmann_weights import histogram, inj, p


def slices(table, n, site):
    half = 1 << site
    low = (1 << half) - 1
    result = [0, 0]
    for i in range(0, 1 << (n-1), half):
        for b in range(2):
            result[b] |= ((table >> (2*i + b*half)) & low) << i
    return result


def active(table, n):
    return sum(0 < a != b > 0 for a,b in (slices(table,n,i) for i in range(n)))


def normalized_weights(n):
    length = 1 << (1 << n)
    freq = [0] * length
    for k, v in histogram(n).items():
        freq[k] = v // inj(n,n)
    total = sum(freq)
    jump = 1
    while jump < length:
        for start in range(0, length, 2*jump):
            for a in range(start, start+jump):
                x, y = freq[a], freq[a+jump]
                freq[a], freq[a+jump] = x+y, x-y
        jump *= 2
    return [Fraction(total-h, 2 << (n*n)) for h in freq]


def main():
    calibrated = []
    for n in (2, 3, 4):
        weights = normalized_weights(n)
        assert weights[1] == 1
        smallest = min(w for t,w in enumerate(weights) if active(t,n)==n)
        assert smallest * p(n) <= Fraction(1,2)
        calibrated.append(smallest)
        print("Active sites, enumerated truth tables, least normalized density:", n, len(weights), smallest)
    assert calibrated == [Fraction(5,4), Fraction(43,32), Fraction(709,512)]


if __name__ == "__main__":
    main()
