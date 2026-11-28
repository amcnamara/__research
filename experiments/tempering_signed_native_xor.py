"""Exact controls for a temperature-uniform Hamming barrier on native XOR loss."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb

from uniform_xor_packet_failures import finite_scopes, image_words, literal_failures


def entropy_margin():
    z = F(9051, 100000)
    assert (1 + z)**8 > 2
    lower = F(1)
    for j in range(4000):
        left = F(100 + j, 5000)
        right = left + F(1, 5000)
        cost = sum(left**(2*k) / (2*k*(2*k-1)) for k in range(1, 13))
        u = z * right**3
        gain = 8*(u - u*u/2 + u**3/3)
        lower = min(lower, cost-gain)
    assert left + F(1, 5000) == F(82, 100)
    assert lower > F(1, 6000)
    # Outside the shell p >= (1 - .02^3)/2 > .499. Chernoff at base 3.
    assert F(1, 2)*(1-F(1, 50)**3) > F(499, 1000)
    assert 3**2 * (1 - F(2, 3)*F(499, 1000))**8 < F(1, 2)
    return lower


@cache
def xor_weights(rows, a, b):
    result = {}
    for overlap in range(max(0, a+b-rows), min(a, b)+1):
        mass = F(comb(a, overlap)*comb(rows-a, b-overlap), comb(rows, b))
        result[a+b-2*overlap] = mass
    return result


def check_conditioning():
    tests = 0
    for rows in (4, 6, 8):
        for counts in product(range(rows+1), repeat=3):
            hist = Counter()
            for ab, p in xor_weights(rows, *counts[:2]).items():
                for weight, q in xor_weights(rows, ab, counts[2]).items():
                    hist[weight] += p*q
            means = [1 - F(2*k, rows) for k in counts]
            violation = (1-means[0]*means[1]*means[2])/2
            mode = F(1)
            for k in counts:
                x = F(k, rows)
                mode *= comb(rows, k)*x**k*(1-x)**(rows-k)
            assert mode >= F(1, (rows+1)**3) and sum(hist.values()) == 1
            for eta in (F(0), F(1, 8), F(3, 4), F(7, 8), F(1)):
                actual = sum(p*eta**k for k, p in hist.items())
                iid = (1 - (1-eta)*violation)**rows
                assert mode*actual <= iid
                tests += 1
    return tests


def gauges(side):
    part = (1 << side)-1
    a, b, c = part, part << side, part << (2*side)
    return (0, a | b, a | c, b | c)


def fixture():
    scopes = finite_scopes()
    n, rows = 15, len(scopes)
    image = image_words(scopes, n)
    planted = 0b101011001100101
    charge = image[planted]
    literal_failures(scopes, charge, n)
    histogram = Counter()
    phases = [planted ^ g for g in gauges(5)]
    for word, syndrome in enumerate(image):
        distance = min((word ^ p).bit_count() for p in phases)
        loss = (syndrome ^ charge).bit_count()
        histogram[distance, loss] += 1
        assert (loss == 0) == (word in phases)
    partitions = 0
    for eta in (F(0), F(1, 2**256), F(1, 3), F(3, 4), F(5, 6), F(7, 8), F(1)):
        total = sum(count * eta**v for (_, v), count in histogram.items())
        assert total >= len(phases) and total >= 2**n*((1+eta)/2)**rows
        partitions += 1
    far = 0x5c14312c5cabfc07eb76709163cc97
    assert min((syndrome ^ far).bit_count() for syndrome in image) == 40
    return len(image), partitions, len(histogram)


def type_centers(counts, side):
    return [sum(side - k if flip else k for k, flip in zip(counts, mask))
            for mask in ((0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1))]


def check_moves():
    pairs = 0
    for side in (4, 7, 12):
        n = 3*side
        labels = []
        for counts in product(range(side+1), repeat=3):
            distances = type_centers(counts, side)
            nearest = min(distances)
            if 9*n <= 100*nearest <= 49*n:
                continue
            labels.append((counts, distances.index(nearest) if 100*nearest < 9*n else -1))
        for a, start in labels:
            for b, end in labels:
                if start != end:
                    assert 5*sum(abs(x-y) for x, y in zip(a, b)) > 2*n
                    pairs += 1
    return pairs


def check_replica_medians():
    tests = 0
    for other in product((F(0), F(1, 10), F(1, 2), F(1)), repeat=4):
        counts = {0: F(1)}
        for p in (*other, F(6, 25)):
            new = Counter()
            for k, mass in counts.items():
                new[k] += (1-p)*mass
                new[k+1] += p*mass
            counts = new
        probabilities = [sum(p for j, p in counts.items() if j <= k) for k in counts]
        assert max(counts.values()) <= F(19, 25)
        assert any(F(1, 10) <= v <= F(9, 10) for v in probabilities)
        tests += 1
    return tests


if __name__ == "__main__":
    margin = entropy_margin()
    conditional = check_conditioning()
    words, temperatures, cells = fixture()
    pairs = check_moves()
    medians = check_replica_medians()
    print(f"Verified 4,000 rational entropy intervals, margin >= {float(margin):.9f} nats; "
          f"{conditional:,} conditioned scalar weights.")
    print(f"Verified {words:,} signed old words, {cells} distance/loss bins, "
          f"{temperatures} native partitions and a far signing of minimum 40.")
    print(f"Verified {pairs:,} changes of phase type and {medians} independent replica counts.")
