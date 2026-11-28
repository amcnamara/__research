"""Exact controls for adaptive access to the signs of a thermal equality path."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


def binomial(n, p):
    return [comb(n, j) * p**j * (1 - p)**(n-j) for j in range(n+1)]


def proposal_counts(n, k):
    r = n - k
    fair = binomial(k, Fraction(1, 2))
    return [((fair[j] if j <= k else 0)
             + sum(fair[max(0, j-r):min(k, j)+1]) / (r + 1)) / 2 for j in range(n+1)]


def check_transcripts(n, r):
    k = n - r
    counts = Counter()
    for hidden in range(1 << n):
        remaining = list(range(n))
        transcript = []
        for i in range(r):
            previous = sum(bit for _, bit in transcript)
            site = remaining.pop((2 * previous + i) % len(remaining))
            transcript.append((site, (hidden >> site) & 1))
        parity = sum(bit for _, bit in transcript) % 2
        queried_errors = sum((parity ^ (site % 2)) != bit for site, bit in transcript)
        unknown_errors = sum((parity ^ (site % 2)) != ((hidden >> site) & 1) for site in remaining)
        counts[queried_errors, unknown_errors] += 1
    for j in range(r+1):
        total = sum(counts[j, b] for b in range(k+1))
        assert all(2**k * counts[j, b] == total * comb(k, b) for b in range(k+1))
    return 1 << n


def check_masks(n, r):
    k = n - r
    output = [Fraction(0)] * (1 << n)
    num_masks = comb(n, r)
    # The hidden sign word is zero. Translation gives the other input signs.
    for known in combinations(range(n), r):
        absent = sorted(set(range(n)) - set(known))
        for j in range(r + 1):
            mix = Fraction(1, 2 * (r+1)) + Fraction(j == 0, 2)
            atom = mix / (num_masks * comb(r, j) * 2**k)
            for wrong in combinations(known, j):
                base = sum(1 << i for i in wrong)
                for fill in range(1 << k):
                    word = base | sum(((fill >> i) & 1) << site for i, site in enumerate(absent))
                    output[word] += atom
    q = proposal_counts(n, k)
    assert sum(output) == sum(q) == 1
    assert all(value * comb(n, j.bit_count()) == q[j.bit_count()] for j, value in enumerate(output))
    for p in (Fraction(1, 8), Fraction(1, 4), Fraction(2, 5)):
        target = binomial(n, p)
        scalar = sum(a*a/b for a, b in zip(target, q))
        direct = sum((p**x.bit_count() * (1-p)**(n-x.bit_count()))**2 / mass
                     for x, mass in enumerate(output))
        assert scalar == direct
    return len(output)


if __name__ == "__main__":
    transcripts = sum(check_transcripts(n, r) for n in range(1, 10) for r in range(n+1))
    atoms = sum(check_masks(n, r) for n in range(1, 7) for r in range(n+1))
    print(f"Verified {transcripts:,} adaptive input traces and {atoms:,} symmetrized proposal atoms.")
    for n in (32, 128, 512):
        p = Fraction(1, 4)
        target = binomial(n, p)
        for k in (n//2, 3*n//4):
            q = proposal_counts(n, k)
            moment = sum(a*a/b for a, b in zip(target, q))
            print(f"{n} path edges, {k} signs unread, p=1/4: C={float(moment):.8g}")
