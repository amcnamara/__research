"""Check a SAT promise read by the parity of the first 24 physical path outputs."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random


def corner_clause(corner, offset):
    """Give a clause whose unique false three-bit word is corner."""
    signed = tuple(-(i + 1) if corner >> i & 1 else i + 1 for i in range(3))
    offset %= 3
    return signed[offset:] + signed[:offset]


def switch_clauses(clauses, calibration):
    # Source variables are 1,2,3. Use 4 for the switch and 5+j for the private helper.
    result = [(4, 4, 4)] * calibration
    for j, (a, b, c) in enumerate(clauses):
        helper = 5 + j
        result.extend(((-4, a, helper), (-helper, b, c)))
    return result


def truth(literal, assignment):
    return ((assignment >> (abs(literal) - 1)) & 1) ^ (literal < 0)


def loss(clauses, assignment):
    return sum(not any(truth(lit, assignment) for lit in clause) for clause in clauses)


def syndrome_word(clauses, assignment):
    word = 0
    for j, clause in enumerate(clauses):
        values = sum(truth(lit, assignment) << i for i, lit in enumerate(clause))
        for subset in range(1, 8):
            parity = 1 ^ ((subset & values).bit_count() % 2)
            word |= parity << (7 * j + subset - 1)
    return word


def evidence(clauses):
    """Signed occurrence paths and four ternary equations per guarded clause."""
    rows = []
    previous = {}
    for j, clause in enumerate(clauses):
        def coordinate(subset):
            return 1 << (7 * j + subset - 1)

        for triple in ((3, 5, 6), (1, 6, 7), (2, 5, 7), (4, 3, 7)):
            rows.append((sum(coordinate(s) for s in triple), 1))
        for i, lit in enumerate(clause):
            bit = coordinate(1 << i)
            if abs(lit) in previous:
                old_bit, old_sign = previous[abs(lit)]
                rows.append((old_bit | bit, old_sign ^ (lit < 0)))
            previous[abs(lit)] = bit, lit < 0
    return rows


def helper_histograms(clauses, calibration):
    # At helper 0 only the first guard can fail. At helper 1 only the second can fail.
    totals = []
    for switch in (0, 1):
        subtotal = Counter()
        for word in range(8):
            local = Counter({calibration * (1 - switch): 1})
            for a, b, c in clauses:
                penalties = (int(switch and not truth(a, word)),
                             int(not (truth(b, word) or truth(c, word))))
                updated = Counter()
                for cost, count in local.items():
                    for extra in penalties:
                        updated[cost + extra] += count
                local = updated
            subtotal.update(local)
        totals.append(subtotal)
    return totals


def small_direct_control():
    assignments = 0
    for corners in product(range(8), repeat=2):
        clauses = [corner_clause(c, i + c) for i, c in enumerate(corners)]
        guarded = switch_clauses(clauses, 1)
        rows = evidence(guarded)
        direct = [Counter(), Counter()]
        for assignment in range(1 << 6):
            switch = (assignment >> 3) & 1
            cost = loss(guarded, assignment)
            code = syndrome_word(guarded, assignment)
            assert code & 1 == 1 - switch
            assert code.bit_count() == 3 * len(guarded) + 4 * cost
            assert all((code & row).bit_count() % 2 == rhs for row, rhs in rows)
            direct[switch][cost] += 1
            assignments += 1
        assert direct == helper_histograms(clauses, 1)
    return assignments


def column_degree_and_rank(rows, nbits):
    degree = Counter()
    pivots = {}
    for mask, _ in rows:
        assert mask.bit_count() in (2, 3)
        rest = mask
        while rest:
            bit = rest & -rest
            degree[bit] += 1
            rest ^= bit
        while mask:
            h = mask.bit_length() - 1
            if h not in pivots:
                pivots[h] = mask
                break
            mask ^= pivots[h]
    assert max(degree.values()) <= 3 and len(degree) == nbits
    return len(pivots)


def parity_odds(lam, active):
    p = 2 * lam / (1 + lam) ** 2 if active else lam / (1 + lam)
    wrong, right = p.numerator, p.denominator - p.numerator
    even, odd = 1, 0
    for _ in range(24):
        even, odd = right * even + wrong * odd, wrong * even + right * odd
    assert even + odd == (right + wrong) ** 24
    assert even - odd == (right - wrong) ** 24
    return Fraction(odd, even)


def integer_masses(histograms, odds):
    """Remove the common chart scale and use one integer denominator for both branches."""
    top = max(max(hist) for hist in histograms)
    num, den = odds.numerator ** 4, odds.denominator ** 4
    powers = [1] * (top + 1)
    for j in range(top):
        powers[j + 1] = powers[j] * num
    scale = 1
    for j in reversed(range(top + 1)):
        powers[j] *= scale
        scale *= den
    return [sum(count * powers[cost] for cost, count in hist.items()) for hist in histograms]


def expanded_checks(rows, nbits):
    # Place copy number i of every block before copy i+1 of any block.
    blocks = [sum(1 << (copy * nbits + bit) for copy in range(24)) for bit in range(nbits)]
    expanded = []
    for mask, rhs in rows:
        raw = 0
        remaining = mask
        while remaining:
            bit = remaining & -remaining
            raw |= blocks[bit.bit_length() - 1]
            remaining ^= bit
        assert raw.bit_count() == 24 * mask.bit_count()
        expanded.append((raw, rhs))
    assert sum(block.bit_count() for block in blocks) == (sum(blocks)).bit_count() == 24 * nbits
    return blocks, expanded


def physical_extension(code, nbits, rng):
    # Give each of the first 23 layers arbitrary outputs, then set the last layer.
    raw = 0
    remaining = code
    for i in range(23):
        layer = rng.getrandbits(nbits)
        raw |= layer << (i * nbits)
        remaining ^= layer
    return raw | (remaining << (23 * nbits))


def complete_controls():
    # The NO minimum is exactly the promised 1/16 loss. The YES source has one witness.
    counts_by_corner = ((0, 2, 4, 4, 5, 5, 6, 6), (2, 4, 4, 4, 4, 4, 5, 5))
    mass_checks = 0
    bit_roles = 0
    rng = Random(2471)
    for no, counts in enumerate(counts_by_corner):
        clauses = [corner_clause(c, j + c) for c, count in enumerate(counts) for j in range(count)]
        m = len(clauses)
        calibration = m // 32
        assert m == 32 and [loss(clauses, word) for word in range(8)] == list(counts)
        native = switch_clauses(clauses, calibration)
        k = 7 * len(native)
        rows = evidence(native)
        assert k == 455 and len(rows) == column_degree_and_rank(rows, k) == k - (m + 4)
        blocks, expanded = expanded_checks(rows, k)
        bit_roles += 24 * k
        # One output per block can always be chosen to realize its prescribed parity.
        for word in range(8):
            for switch, helper in product((0, 1), repeat=2):
                assignment = word | (switch << 3) | (helper * ((1 << m) - 1) << 4)
                code = syndrome_word(native, assignment)
                assert code & 1 == 1 - switch
                assert code.bit_count() == 3 * len(native) + 4 * loss(native, assignment)
                assert all((code & mask).bit_count() % 2 == rhs for mask, rhs in rows)
                raw = physical_extension(code, k, rng)
                assert (raw & blocks[0]).bit_count() % 2 == 1 - switch
                assert all((raw & mask).bit_count() % 2 == rhs for mask, rhs in expanded)

        histograms = helper_histograms(clauses, calibration)
        assert [min(hist) for hist in histograms] == [calibration, min(counts)]
        assert all(sum(hist.values()) == 1 << (3 + m) for hist in histograms)
        wrong_switch = 1 if no else 0
        for active in (False, True):
            lam = Fraction(1, 2**96)
            odds = parity_odds(lam, active)
            assert 0 < odds < 96 * lam < Fraction(1, 2**89)
            masses = integer_masses(histograms, odds)
            wrong = masses[wrong_switch]
            # The physical chart comparison F <= 2^(k/400) holds at original strengths.
            # Using the next whole power of two only weakens the tested bound.
            f_bits = (k + 399) // 400
            assert (wrong << (f_bits + 6 * m)) < sum(masses)
            assert f_bits + (4 * m + 1) + 6 * m < 89 * 4 * calibration
            mass_checks += 1
    return bit_roles, mass_checks


if __name__ == "__main__":
    direct = small_direct_control()
    roles, phases = complete_controls()
    print(f"{direct:,} literal helper assignments across all 64 signed corner pairs.")
    print(f"{roles:,} output roles across the two 32-clause promises, with rank 419 on each.")
    print(f"{phases} exact homogeneous switch error bounds after summing all private helpers.")
