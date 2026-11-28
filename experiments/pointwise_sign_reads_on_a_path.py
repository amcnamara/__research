"""Exact layer probabilities and finite minimax certificates for hidden path signs."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb

from signed_path_thermal_query_threshold import binomial, check_transcripts


def layer_numerators(n, k, p):
    a, b = p.numerator, p.denominator
    target = [comb(n, i)*a**i*(b-a)**(n-i) for i in range(n+1)]
    total = b**n
    assert sum(target) == total
    r, m = n-k, k//2
    shifted = [0]*(r+1)
    shifted[0] += total
    shifted[r] += total
    for j, weight in enumerate(target):
        shifted[min(r, max(0, j-m))] += 2*weight
    fair = [comb(k, j) for j in range(k+1)]
    result = [sum(shifted[h]*fair[j-h] for h in range(max(0, j-k), min(r, j)+1)) for j in range(n+1)]
    assert all(result) and sum(result) == 4*total*2**k
    return target, total, shifted, result


def price(n, k, p):
    target, total, _, result = layer_numerators(n, k, p)
    actual = max(F(4*2**k*x, y) for x, y in zip(target, result))
    endpoint = max(1, F(2**k*target[0], total))
    assert endpoint <= actual <= 2048*endpoint
    return actual, endpoint


def solve(matrix, rhs):
    rows = [list(row)+[x] for row, x in zip(matrix, rhs)]
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        divisor = rows[j][j]
        rows[j] = [v/divisor for v in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [v-row[j]*u for v, u in zip(row, rows[j])]
    return [row[-1] for row in rows]


def exact_optimum(n, k, p):
    """Return matching feasible primal and dual objective values."""
    r = n-k
    target = binomial(n, p)
    fair = binomial(k, F(1, 2))
    matrix = [[fair[j-h] if 0 <= j-h <= k else F(0) for h in range(r+1)] for j in range(n+1)]
    for size in range(1, r+2):
        for shifts in combinations(range(r+1), size):
            for active in combinations(range(n+1), size):
                restricted = [[matrix[j][h] for h in shifts] for j in active]
                primal = solve(restricted, [target[j] for j in active])
                if primal is None or min(primal) < 0:
                    continue
                if any(sum(x*matrix[j][h] for x, h in zip(primal, shifts)) < target[j] for j in range(n+1)):
                    continue
                dual = solve(zip(*restricted), [F(1)]*size)
                if min(dual) < 0:
                    continue
                if any(sum(y*matrix[j][h] for y, j in zip(dual, active)) > 1 for h in range(r+1)):
                    continue
                assert sum(primal) == sum(y*target[j] for y, j in zip(dual, active))
                return sum(primal)
    raise AssertionError("no matching LP certificates")


def one_unread_controls():
    cases = 0
    for n in range(1, 81):
        for p in (F(1, 32), F(2, 7), F(49, 100)):
            two_back = one_back = 0
            for atom in binomial(n, p):
                two_back, one_back = one_back, max(one_back, two_back+atom)
            assert 2*one_back == 1+(1-2*p)**n
            cases += 1
    return cases


def direct_draws():
    checked = 0
    n = 5
    p = F(2, 7)
    for k in range(n+1):
        r = n-k
        target, total, shifted, result = layer_numerators(n, k, p)
        by_word = [F(0)]*(1 << n)
        for queried in combinations(range(n), r):
            hidden = sorted(set(range(n)).difference(queried))
            for h, weight in enumerate(shifted):
                atom = F(weight, 4*total*comb(n, r)*comb(r, h)*2**k)
                for wrong in combinations(queried, h):
                    mask = sum(1 << i for i in wrong)
                    for outside in product(range(2), repeat=k):
                        word = mask | sum(b << i for b, i in zip(outside, hidden))
                        by_word[word] += atom
        assert sum(by_word) == 1
        for word, mass in enumerate(by_word):
            j = word.bit_count()
            assert mass == F(result[j], 4*total*2**k*comb(n, j))
            checked += 1
    return checked


if __name__ == "__main__":
    certified = layers = 0
    for n in range(1, 6):
        for k in range(n+1):
            for p in (F(1, 5), F(1, 3), F(49, 100)):
                optimal = exact_optimum(n, k, p)
                actual, lower = price(n, k, p)
                assert lower <= optimal <= actual
                if k == 1:
                    assert optimal == 1+(1-2*p)**n
                certified += 1
    for n in (*range(1, 29), 48, 96):
        for k in range(n+1):
            for p in (F(1, 2**96), F(1, 32), F(1, 6), F(2, 5), F(49, 100)):
                price(n, k, p)
                layers += n+1
    print(f"Matched {certified} exact minimax primal/dual values and checked {one_unread_controls()} one-unread optima.")
    print(f"Priced {layers:,} finite layers and reconstructed {direct_draws()} individual mask-sampler atom probabilities.")
    transcripts = sum(check_transcripts(7, r) for r in range(8))
    print(f"Checked independence of the hidden errors on {transcripts:,} adaptive sign runs.")
    n, p = 512, F(1, 4)
    critical = max(k for k in range(n+1) if 2**k*(1-p)**n <= 1)
    for k in (critical-1, critical, critical+1, critical+8, n):
        actual, lower = price(n, k, p)
        print(f"n={n}, p={p}, unread={k}: all-correct floor {float(lower):.7g}, constructed maximum ratio {float(actual):.7g}.")
