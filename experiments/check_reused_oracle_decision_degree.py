"""Check shared-table address recovery, robust routing, and verified Fourier witnesses."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

from check_relevant_addresses_by_prefix_resampling import recover, walsh
from field_quotient_equivalence import dot, pow_field
from universal_masks_for_short_oracle_certificates import field_modulus


def address_value(address, point, modulus):
    value = 0
    for position in reversed(range(address.bit_length())):
        value = dot(value, point, modulus) ^ ((address >> position) & 1)
    return value


def mask_columns(buckets, shift, order, modulus):
    return [pow_field(shift ^ b, order - 2, modulus) if shift != b else 0
            for b in buckets]


def mask_word(columns, functional):
    return sum((((column & functional).bit_count() % 2) << i)
               for i, column in enumerate(columns))


def check_long_address_masks():
    bits, degree = 97, 3
    addresses = [(1 << bit) | 1 for bit in (96, 75, 40)]
    bound = 4**degree * ((bits - 1) * comb(degree, 2) + 2 * degree)
    order = 1 << bound.bit_length()
    modulus = field_modulus(bound.bit_length())
    for point in range(order):
        buckets = [address_value(z, point, modulus) for z in addresses]
        if len(set(buckets)) == len(addresses):
            break
    else:
        raise AssertionError("No point separated the three long addresses")
    for shift in range(order):
        if shift in buckets:
            continue
        columns = mask_columns(buckets, shift, order, modulus)
        first, second, third = columns
        if third not in (0, first, second, first ^ second):
            break
    else:
        raise AssertionError("No shift killed every nonconstant parity on these sites")
    counts = Counter(mask_word(columns, a) for a in range(order))
    assert counts == {word: order // 8 for word in range(8)}
    return order


def check_address_recovery():
    # The first four coordinates describe U, the last four V. On this tiny
    # universe we can compare the small panel with every actual table and flip.
    order, modulus = 16, field_modulus(4)
    pairs = set()
    for point in range(order):
        buckets = [address_value(z, point, modulus) for z in range(8)]
        for shift in range(order):
            columns = mask_columns(buckets, shift, order, modulus)
            for a in range(order):
                word = mask_word(columns, a)
                pairs.add((word & 15, word >> 4))
    cases = 0
    for truth_table, sites in product(range(256), ((0, 1, 3), (1, 2, 3))):
        # The background selects a triple, then the decision applies its truth table.
        values = []
        for word in range(16):
            index = sum(((word >> z) & 1) << i for i, z in enumerate(sites))
            values.append((truth_table >> index) & 1)

        def group_changes(group):
            return any(values[u] != values[(u & ~group) | (v & group)] for u, v in pairs)

        found = recover(range(4), 2, group_changes)
        relevant = {z for z in range(4) if any(values[w] != values[w ^ (1 << z)]
                                               for w in range(16))}
        assert found == relevant
        keep = sum(1 << z for z in found)
        assert all(values[w] == values[w & keep] for w in range(16))
        cases += 16
    return cases


def walk_accept(first, second, terminals):
    """Numerator in sixteenths, allowing the two visits to disagree for the control."""
    early, late, main_zero, main_one = terminals
    after_first = 4 if first else 3
    after_second = 3 if second else 4
    return (4 * (4 - after_first) * early + after_first * (4 - after_second) * late
            + after_first * after_second * (main_one if second else main_zero))


def check_shared_walk():
    cases = 0
    for route, table, flags in product(range(4), range(256), product(range(2), repeat=4)):
        parity = ((table >> (2 * route)) & 3).bit_count() % 2
        numerator = walk_accept(parity, parity, flags)
        decision = flags[2 + parity]
        assert numerator >= 12 if decision else numerator <= 4
        cases += 1
    assert walk_accept(0, 1, (0, 0, 0, 1)) == 9
    return cases


def check_adaptive_rounds():
    # Depth two has three internal routing bits and four independent leaf bits.
    # Price every first batch and every reply. A final simultaneous batch must
    # include each remaining bit that changes the answer on its reply class.
    decisions = []
    for table in range(128):
        node = 0
        for _ in range(2):
            node = 2 * node + 1 + ((table >> node) & 1)
        decisions.append((table >> node) & 1)
    best = []
    for size in range(4):
        worst_by_batch = []
        for batch in combinations(range(7), size):
            mask = sum(1 << i for i in batch)
            relevant = {}
            for table, answer in enumerate(decisions):
                reply = table & mask
                sites = relevant.setdefault(reply, set())
                sites.update(i for i in range(7) if i not in batch
                             and decisions[table ^ (1 << i)] != answer)
            worst_by_batch.append(max(map(len, relevant.values())))
        best.append(min(worst_by_batch))
    assert best == [7, 3, 3, 1]
    return best


def fourier_readback(values):
    spectrum = walsh(values)
    assert sum(w * w for w in spectrum) == len(values)**2
    return sum(w * w for bit, w in zip(values, spectrum) if bit)


def check_fourier_probability_mesh():
    errors = []
    for k, width in ((1, 4), (2, 6), (3, 8)):
        support = 1 << (2*k)
        slices = 1 << width
        size = support*slices
        mask = (1 << k) - 1
        base = [((address >> k) & (address & mask)).bit_count() % 2
                for address in range(support)]
        untouched = base * (slices - 1)
        error = Fraction(0)
        for ones in range(support + 1):
            table = [int(address < ones) for address in range(support)] + untouched
            probability = Fraction(fourier_readback(table), size**2)
            distance = abs(probability - Fraction(ones, support))
            assert distance**2 <= Fraction(4, slices)
            error = max(error, distance)
        errors.append(error)
    assert errors == [Fraction(165, 1024), Fraction(1071, 32768), Fraction(7395, 1048576)]
    return errors


def check_fourier_proposals():
    for width, forbidden, midpoints in ((2, 0, 0), (3, 38, 36)):
        size = 1 << width
        counts = Counter(fourier_readback(bits) for bits in product(range(2), repeat=size))
        assert sum(v for k, v in counts.items() if size**2 < 3*k < 2*size**2) == forbidden
        assert counts[size**2 // 2] == midpoints
        # Direct phase sums for each pinned SAT witness, independently of the transform.
        for witness in range(size):
            signs = [(-1)**((z & witness).bit_count() % 2) for z in range(size)]
            total = sum(sum(s * (1 - 2*b) for s, b in zip(signs, bits))**2
                        for bits in product(range(2), repeat=size))
            assert total == (1 << size) * size

    for width in range(3, 9):
        size = 1 << width
        values = [int((z & 7) in (4, 7)) for z in range(size)]
        assert 2 * fourier_readback(values) == size**2
        for witness in (0, size - 1, size // 3):
            linear = [(z & witness).bit_count() % 2 for z in range(size)]
            assert walsh(linear)[witness] == size
            noisy = [bit ^ int(z < size // 8) for z, bit in enumerate(linear)]
            assert 16 * walsh(noisy)[witness]**2 == 9 * size**2
    for width in range(6, 13):
        size = 1 << width
        copies = (size - 1) // 36
        denominator = size**(2 * copies)
        assert 9 * (denominator - (size - 2)**(2 * copies)) < denominator


if __name__ == "__main__":
    print("Long-address masks tested at one separating point and shift:", check_long_address_masks())
    print("Recovered decisions checked on actual shared tables:", check_address_recovery())
    print("Legal shared walks checked on all local terminal patterns:", check_shared_walk())
    print("Optimal last-batch costs with 0, 1, 2, 3 first reads:", check_adaptive_rounds())
    check_fourier_proposals()
    print("Exact Fourier readback and pinned SAT witness probabilities passed.")
    print("Maximum errors on the three Fourier probability grids:", check_fourier_probability_mesh())
