"""Check sharp one-sided parity tests and the associated witness extraction."""

from itertools import combinations_with_replacement, product
from math import comb


class BinaryField:
    def __init__(self, bits):
        self.bits = bits
        self.size = 1 << bits
        self.modulus = {1: 0b11, 2: 0b111, 3: 0b1011,
                        4: 0b10011, 5: 0b100101}[bits]

    def multiply(self, left, right):
        value = 0
        while right:
            if right & 1:
                value ^= left
            right >>= 1
            left <<= 1
            if left & self.size:
                left ^= self.modulus
        return value

    def power(self, value, exponent):
        result = 1
        while exponent:
            if exponent & 1:
                result = self.multiply(result, value)
            value = self.multiply(value, value)
            exponent >>= 1
        return result


def address_weights(field, addresses, seed):
    degree = (addresses - 1) // field.bits
    weights = []
    for w in range(addresses):
        block, index = divmod(w, field.bits)
        if seed == field.size:
            symbol = int(block == degree)
        elif seed == field.size + 1:
            assert degree == 2
            symbol = int(block == 1)
        else:
            symbol = field.power(seed, block)
        weights.append(field.multiply(1 << index, symbol))
    return weights


def all_sums(weights):
    sums = [0]
    for value in weights:
        sums.extend([partial ^ value for partial in sums])
    return sums


def tuple_parity(field, weights, truth):
    valid = [i for i in range(len(weights)) if truth >> i & 1]
    count = 0
    for witnesses in product(valid, repeat=field.bits):
        contribution = 1
        for j, w in enumerate(witnesses):
            contribution = field.multiply(contribution,
                                          field.power(weights[w], 1 << j))
        count ^= contribution & 1
    return count


def recover(sums, truth, addresses):
    lo, hi = 0, addresses
    parent = truth
    while hi - lo > 1:
        mid = (lo + hi) // 2
        left = parent & ((1 << mid) - 1)
        if sums[left]:
            parent = left
            hi = mid
        else:
            parent ^= left
            lo = mid
        assert sums[parent]
    assert parent == 1 << lo and truth >> lo & 1


def check_packed():
    totals = dict(seed_lengths=0, truth_seed_pairs=0, tuple_expansions=0,
                  search_recoveries=0)
    for b in range(1, 5):
        field = BinaryField(b)
        for n_addresses in range(1, 11):
            degree = (n_addresses - 1) // b
            failures = [0] * (1 << n_addresses)
            seed_count = field.size + 1 + int(degree == 2)
            for t in range(seed_count):
                weights = address_weights(field, n_addresses, t)
                sums = all_sums(weights)
                assert sums[0] == 0
                for truth, value in enumerate(sums):
                    failures[truth] += int(value == 0)
                    if n_addresses <= 5:
                        assert tuple_parity(field, weights, truth) == bool(value)
                        totals["tuple_expansions"] += 1
                    if value and n_addresses & (n_addresses - 1) == 0:
                        recover(sums, truth, n_addresses)
                        totals["search_recoveries"] += 1
                assert max(failures[1:]) == min(t + 1, degree)
                totals["truth_seed_pairs"] += len(sums)
                totals["seed_lengths"] += 1
    return totals


def minimax_by_enumeration(addresses, b, seed_count):
    """Enumerate every polynomial with zero constant, including nonlinear ones."""
    monomial_truth_tables = []
    for term in range(1, 1 << addresses):
        if term.bit_count() <= b:
            table = sum(1 << truth for truth in range(1, 1 << addresses)
                        if truth & term == term)
            monomial_truth_tables.append(table)
    functions = all_sums(monomial_truth_tables)
    optimum = seed_count
    examined = 0
    for chosen in combinations_with_replacement(functions, seed_count):
        worst = max(sum(not (value >> truth & 1) for value in chosen)
                    for truth in range(1, 1 << addresses))
        optimum = min(worst, optimum)
        examined += 1
    assert optimum == min(seed_count, (addresses - 1) // b)
    return examined


def check_scaled_projection():
    checks = 0
    for s in range(2, 5):
        field = BinaryField(s)
        for addresses in range(1, 7):
            all_values = [all_sums(address_weights(field, addresses, t))
                          for t in range(field.size)]
            for b in range(1, s + 1):
                projected = (1 << b) - 1
                for truth in range(1, 1 << addresses):
                    roots = sum(values[truth] == 0 for values in all_values)
                    missed = sum(not (field.multiply(u, values[truth]) & projected)
                                 for values in all_values for u in range(field.size))
                    expected = roots * field.size + (field.size - roots) * (1 << (s - b))
                    assert missed == expected
                    checks += 1
    return checks


def exact_multiplicity_degree(addresses, modulus):
    """Find the first inconsistent zero-coefficient constraint by elimination."""
    free = [truth for truth in range(1, 1 << addresses)
            if truth.bit_count() % modulus == 0]
    terms = sorted(range(1 << addresses), key=int.bit_count, reverse=True)
    echelon = {}
    for term in terms:
        # The ANF coefficient on term sums q(truth) over all its subsets.
        # q(0)=1. Nonzero multiples of the modulus are the free values.
        equation = 1
        for j, truth in enumerate(free, 1):
            if truth & term == truth:
                equation |= 1 << j
        while equation > 1:
            pivot = equation.bit_length() - 1
            if pivot not in echelon:
                echelon[pivot] = equation
                break
            equation ^= echelon[pivot]
        if equation == 1:
            return term.bit_count()
    raise AssertionError("q(0)=1 contradicts an identically zero polynomial")


def glued_rejection(truth, addresses, modulus):
    two_part = modulus & -modulus
    ports = two_part - 1
    blocks = addresses // modulus
    if blocks == 0:
        return int(truth == 0)
    final = truth >> (blocks * modulus)
    if final >> ports:
        return 0
    carry = final.bit_count()
    for block in reversed(range(blocks)):
        weight = ((truth >> (block * modulus)) & ((1 << modulus) - 1)).bit_count()
        carry = (weight + carry) % modulus
        if carry > ports:
            return 0
    return int(carry == 0)


def glued_degree(addresses, modulus):
    values = bytearray(glued_rejection(t, addresses, modulus)
                       for t in range(1 << addresses))
    assert values[0]
    assert all(not v or t.bit_count() % modulus == 0 for t, v in enumerate(values))
    for j in range(addresses):
        stride = 1 << j
        for start in range(0, len(values), 2 * stride):
            for pos in range(start, start + stride):
                values[pos + stride] ^= values[pos]
    return max(t.bit_count() for t, bit in enumerate(values) if bit)


def check_modular_degrees():
    cases = construction_cases = 0
    for addresses in range(1, 13):
        for modulus in range(2, 13):
            two_part = modulus & -modulus
            expected = max(m - two_part * (m // modulus) for m in range(addresses + 1))
            assert exact_multiplicity_degree(addresses, modulus) == expected
            assert glued_degree(addresses, modulus) == expected
            cases += 1
            construction_cases += 1
    for addresses, modulus in [(13, 6), (16, 6), (19, 6), (15, 12), (16, 10)]:
        expected = max(m - (modulus & -modulus) * (m // modulus)
                       for m in range(addresses + 1))
        assert glued_degree(addresses, modulus) == expected
        construction_cases += 1
    return cases, construction_cases


def check_odd_fields():
    checks = 0
    for prime in (3, 5):
        for modulus in range(2, 13):
            characteristic_part = 1
            while modulus % (characteristic_part * prime) == 0:
                characteristic_part *= prime
            ports = characteristic_part - 1
            for addresses in range(1, 11):
                blocks = addresses // modulus
                values = []
                for truth in range(1 << addresses):
                    final = truth >> (blocks * modulus)
                    carry = final.bit_count()
                    scalar = int(not (final >> ports))
                    for block in reversed(range(blocks)):
                        weight = ((truth >> (block * modulus)) & ((1 << modulus) - 1)).bit_count()
                        wrap, carry = divmod(carry + weight, modulus)
                        if carry > ports:
                            scalar = 0
                        if wrap and modulus % 2 == 0:
                            scalar *= -1
                    value = scalar % prime if carry == 0 else 0
                    assert not value or truth.bit_count() % modulus == 0
                    values.append(value)
                assert values[0] == 1
                for j in range(addresses):
                    bit = 1 << j
                    for index in range(1 << addresses):
                        if index & bit:
                            values[index] = (values[index] - values[index ^ bit]) % prime
                expected = max(n - characteristic_part * (n // modulus)
                               for n in range(addresses + 1))
                assert max(i.bit_count() for i, val in enumerate(values) if val) == expected
                checks += 1
    return checks


def main():
    print("Packed checks", check_packed())
    candidates = sum(minimax_by_enumeration(n, b, r)
                     for n, b, r in [(3, 1, 3), (4, 1, 3), (3, 2, 2), (3, 2, 3)])
    print("Exhaustive nonlinear candidate seed multisets", candidates)
    checks = 0
    for h in range(1, 7):
        limit = (1 << h) - 1
        for weight in range(257):
            bit = sum(comb(weight, j) for j in range(1, min(weight, limit) + 1)) % 2
            assert bit == bool(weight % (1 << h))
            checks += 1
    print("Multiplicity identities", checks)
    print("Optimal-degree elimination cases, glued polynomials", check_modular_degrees())
    print("Scaled-coordinate exact failure counts", check_scaled_projection())
    print("Odd-characteristic signed Möbius constructions", check_odd_fields())


if __name__ == "__main__":
    main()
