"""Exact tests of disjoint CRT threshold digits, symbolic carries, and single-site rank."""

from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod
from random import Random


@lru_cache(None)
def prime_list(n, lower):
    result = []
    candidate = 7
    while len(result) < n:
        if candidate > lower and all(candidate % i for i in range(2, isqrt(candidate)+1)):
            result.append(candidate)
        candidate += 24
    return result


def make_digits(values, threshold):
    sites = len(values)+1
    divisor = 8*(sum(values)+1)
    k = (1000*sites*(divisor+1)-1).bit_length()+4
    primes = prime_list(sites*k, k+2)
    moduli = [prod(primes[i*k:(i+1)*k]) for i in range(sites)]
    targets = [1-Fraction(2*threshold-1, 2*divisor)] + [Fraction(v, divisor) for v in values]
    digits = []
    for q, h in zip(moduli, targets):
        below = (q*h) // 6
        choices = [6*(below+j) for j in range(k+1) if gcd(6*(below+j), q) == 1]
        a = min(choices, key=lambda x: abs(x-q*h))
        assert 0 < a < q and 6*(a//6) == a and abs(Fraction(a, q)-h) < Fraction(1, 8*sites*divisor)
        digits.append(a)
    length = prod(moduli)
    exponents = [a*(length//q) for a, q in zip(digits, moduli)]
    assert length % 3 == 1 and 4*sum(exponents) < 5*length
    return length, exponents


def subsums(values):
    result = [0]
    for v in values:
        result += [s+v for s in result]
    return result


def integer_and_binary_tests():
    rng = Random(751)
    cases = words = 0
    for m in range(1, 5):
        for trial in range(4):
            original = [rng.randrange(1, 15) for i in range(m)]
            target = rng.randrange(1, sum(original)+1)
            count = subsums(original).count(target)
            k = m+1
            for mode in ('exact', 'parity'):
                z = (1 << k) if mode == 'exact' else 2
                items = [w*(k+1) for w in original]+[1]*k if mode == 'exact' else original+[1]
                b = (k+1)*target+1 if mode == 'exact' else target+1
                length, exponents = make_digits(items, b)
                weight = subsums(items)
                seen = set()
                count_wrapped = val4 = 0
                for mask, exponent in enumerate(subsums(exponents)):
                    carry, r = divmod(exponent, length)
                    assert carry == int((mask & 1) and weight[mask//2] >= b)
                    assert r not in seen
                    seen.add(r)
                    if carry:
                        count_wrapped += 1
                        val4 ^= (1, 2, 3)[r % 3]
                    words += 1
                assert (-count_wrapped) % z == count % z
                assert val4 == (3 if count % 2 else 0)
                cases += 1
    return cases, words


def symbolic_hamiltonian():
    # In a loopless three-vertex digraph, every permutation cycle cover is one cycle.
    edges = [(i, j) for i in range(3) for j in range(3) if i != j]
    w = [4**i+4**(3+j) for i, j in edges]
    target = sum(4**k for k in range(6))
    length, exponents = make_digits(w+[1], target+1)
    table = {}
    for mask, exponent in enumerate(subsums(exponents)):
        if exponent >= length:
            marks = (mask >> 1) & 63
            table[marks] = table.get(marks, 0) ^ (1, 2, 3)[(exponent-length) % 3]
    expected = set()
    for middle, last in ((1, 2), (2, 1)):
        arcs = [(0, middle), (middle, last), (last, 0)]
        expected.add(sum(1 << edges.index(a) for a in arcs))
    assert {s: v for s,v in table.items() if v} == {s: 3 for s in expected}
    return len(table)


MULT = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]


def rank4(mat):
    arr = [row[:] for row in mat]
    k = 0
    for j in range(len(arr[0])):
        idx = next((i for i in range(k, len(arr)) if arr[i][j]), None)
        if idx is None:
            continue
        arr[k], arr[idx] = arr[idx], arr[k]
        inv = [0, 1, 3, 2][arr[k][j]]
        arr[k] = [MULT[inv][v] for v in arr[k]]
        for i in range(k+1, len(arr)):
            t = arr[i][j]
            if t:
                arr[i] = [a ^ MULT[t][b] for a, b in zip(arr[i], arr[k])]
        k += 1
    return k


def rank_cases():
    rng = Random(828)
    results = []
    for m in (4, 5, 6):
        primes = prime_list(2*m, m*m)
        length = prod(primes)
        exponents = [(length//p)*rng.randrange(1, p) for p in primes]
        left, right = subsums(exponents[:m]), subsums(exponents[m:])
        rem = [[(1, 2, 3)[((a+b) % length) % 3] for b in right] for a in left]
        # Each original monomial may wrap more than once in this separate experiment.
        quo = []
        for a in left:
            row = []
            for b in right:
                d, r = divmod(a+b, length)
                val = 0
                for j in range(d):
                    val ^= (1, 2, 3)[(r+j*length) % 3]
                row.append(val)
            quo.append(row)
        rr, rq = rank4(rem), rank4(quo)
        assert rq >= rr-1
        boolean = [r[:] for r in rem]
        for j in range(m):
            for mask in range(1 << m):
                if mask >> j & 1:
                    for h in range(1 << m):
                        boolean[mask][h] ^= boolean[mask ^ (1 << j)][h]
            for row in boolean:
                for mask in range(1 << m):
                    if mask >> j & 1:
                        row[mask] ^= row[mask ^ (1 << j)]
        assert rank4(boolean) == rr
        results.append((rr, rq))
    return results


if __name__ == '__main__':
    cases, words = integer_and_binary_tests()
    marks = symbolic_hamiltonian()
    ranks = rank_cases()
    print(f"{cases} exact and parity threshold reductions, {words} CRT words; "
          f"HC3 coefficients ({marks} accumulated mark patterns); ranks (R,Q) {ranks}.")
