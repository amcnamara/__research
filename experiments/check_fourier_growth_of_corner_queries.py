"""Exact controls for secret Fourier growth under an indexed full-corner XOR query."""

from fractions import Fraction as F
from itertools import permutations
from math import isqrt


def character(mask, word):
    return (-1) ** ((mask & word).bit_count() % 2)


def walsh(values):
    """Unnormalized Walsh transform in subset-mask order."""
    result = list(values)
    stride = 1
    while stride < len(result):
        for start in range(0, len(result), 2 * stride):
            for left in range(start, start + stride):
                right = left + stride
                a, b = result[left], result[right]
                result[left], result[right] = a + b, a - b
        stride *= 2
    return result


def exact_rank(matrix):
    rows = [row[:] for row in matrix]
    pivots = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(pivots, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[pivots], rows[pivot] = rows[pivot], rows[pivots]
        for i in range(pivots + 1, len(rows)):
            if rows[i][col]:
                ratio = rows[i][col] / rows[pivots][col]
                rows[i] = [x - ratio * y for x, y in zip(rows[i], rows[pivots])]
        pivots += 1
    return pivots


def reflection_trace(k, z):
    return 4 * ((z + 1 / z) / 2) ** (2 * k) - 2


def check_singular_polynomials():
    polynomial_count = entry_count = 0
    for k in range(1, 6):
        n = 1 << k
        # The transform of a point reflection gives its entire Walsh matrix
        # by indexing at s XOR t. Check every center before using similarity.
        for center in range(n):
            phase = [1 - 2 * (x == center) for x in range(n)]
            transform = walsh(phase)
            for s in range(n):
                for t in range(n):
                    assert transform[s ^ t] == n * (s == t) - (
                        2 * character(s, center) * character(t, center)
                    )
                    entry_count += 1
        for z in (F(1), F(4, 5), F(5, 4), F(26, 25)):
            scale = [z ** s.bit_count() for s in range(n)]
            matrix = [[int(s == t) - F(2, n) * scale[s] / scale[t]
                       for t in range(n)] for s in range(n)]
            columns = list(zip(*matrix))
            delta = [[sum(x * y for x, y in zip(left, right)) - (s == t)
                      for t, right in enumerate(columns)] for s, left in enumerate(columns)]
            # A real symmetric matrix of rank at most two has all higher
            # elementary symmetric polynomials zero. Compute the first two
            # from literal Gram entries, shifting the spectral variable by 1.
            assert exact_rank(delta) == (0 if z == 1 else 2)
            trace = sum(delta[i][i] for i in range(n))
            e2 = sum(delta[i][i] * delta[j][j] - delta[i][j] ** 2
                     for i in range(n) for j in range(i))
            assert trace + 2 == reflection_trace(k, z)
            assert 1 + trace + e2 == 1
            # Every other tested center conjugates this Gram matrix by a
            # diagonal sign matrix, which commutes with the weight scaling.
            polynomial_count += n
    return polynomial_count, entry_count


def public_corner(order, local_word):
    return next(corner for corner in order if corner != local_word)


def check_full_answer():
    counts = [0, 0]
    translations = 0
    for parity in range(2):
        allowed = [x for x in range(8) if x.bit_count() % 2 == parity]
        for order in permutations(allowed):
            for mask in range(8):
                baseline = character(mask, order[0])
                reflected = baseline != character(mask, order[1])
                phase = [character(mask, public_corner(order, x)) for x in range(8)]
                assert phase == [baseline * (-1 if reflected and x == order[0] else 1)
                                 for x in range(8)]
                counts[reflected] += 1
                for x, sign in enumerate(phase):
                    answer = public_corner(order, x)
                    for input_word in range(8):
                        assert character(mask, input_word ^ answer) == sign * character(
                            mask, input_word
                        )
                        translations += 1
    return counts, translations


def upper_root(trace, determinant, precision=10**10):
    """Outward rational enclosure of the larger root of x² - trace*x + determinant."""
    disc = trace ** 2 - 4 * determinant
    assert disc >= 0
    scaled = disc * precision ** 2
    upper = F(isqrt(scaled.numerator // scaled.denominator) + 1, precision)
    assert upper ** 2 >= disc
    result = (trace + upper) / 2
    assert result >= trace / 2 and result ** 2 - trace * result + determinant >= 0
    return result


def check_threshold():
    # The one-bit weighted Walsh transform has squared entries
    # 1/2, b²/2, a²/2 and a²b²/2. Its squared determinant is a²b².
    z, a = F(26, 25), F(99125, 100000)
    b = 1 / z
    walsh_norm = upper_root((1 + a*a) * (1 + b*b) / 2, (a*b) ** 2)
    query_norm = upper_root(reflection_trace(3, z), F(1))
    # 2 * (25/64) * 288 = 225, (1/144) * 288 = 2.
    assert walsh_norm ** 288 * query_norm ** 2 < F(999, 1000) * a ** 225
    return z, a, walsh_norm, query_norm


def h_gate(state, bit):
    """Unnormalized Hadamard, with a factor of two in the squared norm."""
    result = state[:]
    for x in range(len(state)):
        if not x & (1 << bit):
            y = x ^ (1 << bit)
            result[x], result[y] = state[x] + state[y], state[x] - state[y]
    return result


def xor_query(secret, state, orders):
    # High workspace bit addresses one of two overlapping triples. The other
    # three bits are the full answer register, in the computational basis.
    result = [0] * len(state)
    for w, amplitude in enumerate(state):
        address = w >> 3
        local = (secret >> address) & 7
        result[w ^ public_corner(orders[address], local)] = amplitude
    return result


def fourier_columns(states):
    return [walsh(column) for column in zip(*states)]


def weighted_mass(states, denominator, z):
    n = len(states)
    fourier = fourier_columns(states)
    return sum(z ** (2 * s.bit_count()) * sum(column[s] ** 2 for column in fourier)
               for s in range(n)) / (n ** 2 * denominator)


def check_circuit(z, a, walsh_norm, query_norm):
    # Four secret bits, two coherent addresses, 3-bit XOR answers and a final
    # 4-bit guess. Every row of states is the actual circuit for one secret.
    n = 16
    states = [[int(w == 1) for w in range(n)] for _ in range(n)]
    denominator = 1
    schedules = [
        ((3, 0), ((0, 3, 5, 6), (7, 4, 2, 1))),
        ((3, 1), ((5, 6, 0, 3), (1, 2, 7, 4))),
        ((2, 3), ((2, 1, 4, 7), (6, 0, 5, 3))),
    ]
    increases = 0
    for gates, orders in schedules:
        before = weighted_mass(states, denominator, z)
        for gate in gates:
            states = [h_gate(state, gate) for state in states]
            denominator *= 2
        assert weighted_mass(states, denominator, z) == before
        assert any(any(state[:8]) and any(state[8:]) for state in states)
        states = [xor_query(secret, state, orders) for secret, state in enumerate(states)]
        after = weighted_mass(states, denominator, z)
        assert after <= before * query_norm
        increases += after > before
    assert increases and len({tuple(row) for row in states}) > 1
    states = [h_gate(state, 0) for state in states]
    denominator *= 2
    assert all(sum(value ** 2 for value in row) == denominator for row in states)

    radius = 1
    direct = F(sum(state[guess] ** 2 for x, state in enumerate(states) for guess in range(n)
                   if (guess ^ x).bit_count() <= radius), n * denominator)
    disk = walsh([int(x.bit_count() <= radius) for x in range(n)])
    spectral = sum(column[s] * column[t] * character(s ^ t, guess) * disk[s ^ t]
                   for guess, column in enumerate(fourier_columns(states))
                   for s in range(n) for t in range(n))
    assert F(spectral, n ** 3 * denominator) == direct
    mass = weighted_mass(states, denominator, z)
    assert direct <= walsh_norm ** 4 * a ** (-2 * radius) * mass
    assert 0 < direct < 1 and direct != F(5, 16)
    return len(schedules), increases, direct


def main():
    polynomials, entries = check_singular_polynomials()
    counts, translations = check_full_answer()
    z, a, walsh_norm, query_norm = check_threshold()
    calls, increases, probability = check_circuit(z, a, walsh_norm, query_norm)
    print(f"{polynomials} signed singular polynomials, {entries} literal Walsh entries")
    print(f"{counts[0]} identity and {counts[1]} reflection characters, "
          f"{translations} XOR translations")
    print("At q/n <= 1/144 and radius/n <= 25/64 the success bound is "
          "at most (999/1000)^(n/288).")
    print(f"{calls} overlapping coherent queries, {increases} weight increases, "
          f"exact radius-one success {probability}")


if __name__ == "__main__":
    main()
