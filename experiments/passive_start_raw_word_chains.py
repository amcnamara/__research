"""Exact controls for a local-chain barrier in the clamped physical raw law."""

from fractions import Fraction as F
from itertools import product
from math import isqrt


BITS = (0, 1)


def check_chart_factors():
    count = 0
    for penalty in (F(1, 2), F(1, 17), F(1, 257)):
        for literals in product(BITS, repeat=3):
            a, b, c = literals
            for selector in BITS:
                weight = F(0)
                for gate in BITS:
                    wrong = gate != (selector and not a)
                    trailing = gate and not (b or c)
                    weight += penalty ** (int(wrong) + int(trailing))
                if selector and not any(literals):
                    assert weight == 2 * penalty
                else:
                    assert weight <= 1 + penalty
                if not selector:
                    assert (0 != (selector and not a)) is False
                count += 1
    return count


def fail_probability(clause, fixed):
    free = set()
    for literal in clause:
        variable = abs(literal) - 1
        if variable not in fixed:
            free.add(variable)
        elif (fixed[variable] == 1) == (literal > 0):
            return F(0)
    return F(1, 2 ** len(free))


def failure_count(clauses, word):
    return sum(all((word[abs(lit) - 1] == 1) != (lit > 0) for lit in row)
               for row in clauses)


def greedy_origin(clauses, n):
    fixed = {}
    for i in range(n):
        scores = []
        for bit in BITS:
            fixed[i] = bit
            scores.append(sum(fail_probability(row, fixed) for row in clauses))
        fixed[i] = int(scores[1] > scores[0])
    return tuple(fixed[i] for i in range(n))


def check_reorientation():
    rows = [tuple((2 * sign - 1) * (i + 1) for i, sign in enumerate(signs))
            for signs in product(BITS, repeat=3)]
    tests = 0
    for mask in range(1, 1 << len(rows)):
        clauses = [row for i, row in enumerate(rows) if mask >> i & 1]
        origin = greedy_origin(clauses, 3)
        f0 = failure_count(clauses, origin)
        assert 8 * f0 >= len(clauses)
        switched = [tuple(-lit if origin[abs(lit) - 1] else lit for lit in row)
                    for row in clauses]
        for word in product(BITS, repeat=3):
            original = tuple(x ^ b for x, b in zip(word, origin))
            failures = failure_count(switched, word)
            assert failures == failure_count(clauses, original)
            assert failures >= f0 - len(clauses) * sum(word)
            tests += 1
    return tests


def check_bounds():
    # Compare the two cyclic chart bases with 1/1000 without extracting roots.
    penalty = F(1, 2 ** 96)
    v = F(101, 100) * (1 + F(1, 6400))
    assert (2000 * v**3 * (1 + penalty)**4)**8 * penalty < 1
    assert (16000 * v**3 * (1 + penalty))**4 * 2 * penalty < 1
    # These linear inequalities apply to every occurrence bound D >= 1.
    assert F(5000, 128) > 38 and F(3 * (5000 - 1), 32) > 38
    for n in range(16, 4097):
        selectors = (1 + isqrt(2 * n - 1)) ** 2
        assert 2 * n <= selectors <= 3 * n
    n = 16
    full_mask = (1 << n) - 1
    worst_shell = n
    shell_size = 0
    for bits in range(1 << n):
        rotate = ((bits << 1) | (bits >> (n - 1))) & full_mask
        twice = ((rotate << 1) | (rotate >> (n - 1))) & full_mask
        failures = n - (bits | rotate | twice).bit_count()
        ones = bits.bit_count()
        assert failures >= n - 3 * ones
        if n <= 8 * ones and 4 * ones <= n:
            worst_shell = min(worst_shell, failures)
            shell_size += 1
    assert worst_shell == n // 4
    return shell_size, worst_shell


def check_nonreversible_chain():
    # Sites follow the directed binary Gray cycle 00,01,11,10,00. Equal flow
    # at each edge makes the given weights stationary even though no edge reverses.
    weights = (100, 1, 200, 2)
    advance = tuple(F(1, 2 * w) for w in weights)
    for i, w in enumerate(weights):
        assert w * (1 - advance[i]) + weights[i - 1] * advance[i - 1] == w
    law = [F(1), F(0), F(0), F(0)]
    before_hit = law[:]
    shell_ratio = F(weights[1] + weights[3], weights[0])
    for t in range(1, 32):
        law = [law[i] * (1 - advance[i]) + law[i - 1] * advance[i - 1]
               for i in range(4)]
        before_hit = [before_hit[i] * (1 - advance[i])
                      + before_hit[i - 1] * advance[i - 1] for i in range(4)]
        before_hit[2] = F(0)
        assert law[1] + law[3] <= shell_ratio
        assert 1 - sum(before_hit) <= t * shell_ratio


def main():
    chart_checks = check_chart_factors()
    signs_checked = check_reorientation()
    shell_size, worst = check_bounds()
    check_nonreversible_chain()
    print(f"{chart_checks} gate factors; {signs_checked} switched words on 255 formulas; "
          f"{shell_size} shell words on the 16-cycle with minimum {worst} failed clauses.")
    print("Exact exponent comparisons and 31 directed-chain visits and hitting bounds passed.")


if __name__ == "__main__":
    main()
