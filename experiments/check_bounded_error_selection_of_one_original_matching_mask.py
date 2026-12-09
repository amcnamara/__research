"""Exact common-output tests and nested gate amplitudes at the one-extra boundary."""

from fractions import Fraction
from itertools import permutations
from math import comb, e, exp, factorial, log
from random import Random

import numpy as np

from coherent_entry_selection_on_a_matching_with_one_extra_cell import choose_mask
from fixed_permission_masks_on_numbered_matching_supergraphs import permutation_edges


def exhaustive(n, rng):
    perms = tuple(permutations(range(n)))
    bits = tuple(map(permutation_edges, perms))
    full = (1 << (n*n)) - 1
    coupled, boards = 0, {}
    for pi, p in zip(perms, bits):
        for a in range(n):
            for b in range(n):
                if a == b:
                    continue
                extra0 = 1 << (n*a + pi[b])
                extra1 = 1 << (n*a + pi[a])
                z0 = p | extra0
                z1 = (z0 ^ (1 << (n*b + pi[b]))) | (1 << (n*b + pi[a]))
                assert z0 & extra1 and z1 & extra0
                assert z1 ^ extra1 in bits
                assert (z0 ^ z1).bit_count() == 2
                boards[z0] = (p, extra0)
                coupled += 1
    assert len(boards) == coupled == factorial(n) * n * (n-1)
    best = ties = 0
    for mask in range(full+1):
        contains = sum(p & mask == p for p in bits)
        hits = contains * (n*n - mask.bit_count())
        direct = sum(mask & z == p for z, (p, _) in boards.items())
        assert hits == direct
        if hits > best:
            best, ties = hits, 0
        ties += int(hits == best)
    ratio = Fraction(best, coupled)
    assert ratio == {2: Fraction(1, 2), 3: Fraction(2, 9), 4: Fraction(1, 8)}[n]
    max_leak = 0.
    worst = 1.
    for z, (_, extra) in list(boards.items()) + [(p, (p, 0)) for p in bits]:
        board = tuple(tuple(bool(z & (1 << (n*i+j))) for j in range(n)) for i in range(n))
        keep, (rows, cols), leak, queries = choose_mask(board, rng)
        assert keep == full ^ extra
        if extra:
            a, b = divmod(extra.bit_length()-1, n)
            success = rows[a] * cols[b]
        else:
            success = 1 - (1-rows[-1]) * (1-cols[-1])
        max_leak, worst = max(leak, max_leak), min(worst, success)
    assert worst > 1 - 1.e-9
    print("Side, fixed masks, uniform paired inputs, optimal fixed success and ties, coherent tables,"
          " maximum scratch leakage, minimum success, counted entry queries:",
          n, full+1, coupled, ratio, ties, len(boards)+len(bits), max_leak, worst, queries, flush=True)


def coupling_tests():
    totals = []
    for n in (3, 4, 5):
        perms = list(permutations(range(n)))
        limit = n
        total_hits = touched = common_leaves = successes = pairs = 0

        def strategy(board):
            left = list(range(n*n))
            transcript = []
            code = 13
            while len(transcript) < limit:
                address = left.pop(code % len(left))
                value = (board >> address) & 1
                transcript.append((address, value))
                code = (29*code + 11*address + 7*value + 3) % 8191
            return code, transcript

        for pi in perms:
            p = permutation_edges(pi)
            _, pure = strategy(p)
            seen = {i for i, _ in pure}
            total_hits += sum(x for _, x in pure)
            for a in range(n):
                for b in range(n):
                    if a == b:
                        continue
                    c, d, h = n*a+pi[b], n*b+pi[a], n*b+pi[b]
                    z0, z1 = p | (1 << c), (p ^ (1 << h)) | (1 << c) | (1 << d)
                    code0, path0 = strategy(z0)
                    code1, path1 = strategy(z1)
                    if seen.isdisjoint((c, d, h)):
                        assert path0 == path1 == pure and code0 == code1
                        common_leaves += 1
                    else:
                        touched += 1
                    # One arbitrary transcript-dependent dense mask; successful
                    # masks need opposite choices on the two cells of row a.
                    masks = [Random(code).getrandbits(n*n) for code in (code0, code1)]
                    score = int((masks[0] & z0) == p) + int((masks[1] & z1) == z1 ^ (1 << (n*a+pi[a])))
                    if code0 == code1:
                        assert score <= 1
                    successes += score
                    pairs += 1
        assert successes <= pairs + touched
        assert Fraction(touched, pairs) <= Fraction(2*limit, n*(n-1)) + Fraction(total_hits, n*len(perms))
        # Also check the positive-hit bound for adaptive policies through all pure inputs.
        remaining = [sum(x for _, x in strategy(permutation_edges(pi))[1]) for pi in perms]
        for d in range(1, n+1):
            assert Fraction(sum(h >= d for h in remaining), len(perms)) <= Fraction(
                comb(limit, d) * factorial(n-d), factorial(n))
        totals.append((n, pairs, touched, common_leaves, total_hits))
    print("Adaptive paired worlds, touched and common reference transcripts, pure edge hits:", totals)
    for n in range(64, 2049):
        d = (n+5)//6
        q = n*n//32
        ratio = Fraction(1, 2) * (1 + Fraction(2*q, n*(n-1)) + Fraction(d-1, n) + Fraction(5, 8)**d)
        assert ratio < Fraction(5, 8)


def zero_query_envelope():
    """Finite constants from the permanent bound, using the actual factorial averages."""
    previous, deranged = 1, 0
    log_factorial = 0.
    previous_mean = 0.
    least_difference = 1.
    for n in range(2, 513):
        previous, deranged = deranged, (n-1) * (deranged + previous)
        log_factorial += log(n)
        mean = log_factorial/n
        least_difference = min(least_difference, mean - previous_mean)
        previous_mean = mean
        c = n*least_difference
        lower = Fraction(deranged, factorial(n)*(n-1))
        upper = 1/(e*c*(n-1))
        assert float(lower) <= upper + 1.e-12
        if n in (2, 3, 4, 8, 32, 128, 512):
            # For small n evaluate the integer-hole maximum, also valid when
            # a row is empty since its success vanishes.
            finite = max(h/(n*(n-1)) * exp(-c*h/n) for h in range(n*n+1))
            assert float(lower) <= finite + 1.e-12
            print("Zero-read complement and permanent upper, each multiplied by side:", n,
                  n*float(lower), n*finite, flush=True)


if __name__ == "__main__":
    gen = np.random.default_rng(91229)
    for n in (2, 3, 4):
        exhaustive(n, gen)
    coupling_tests()
    zero_query_envelope()
