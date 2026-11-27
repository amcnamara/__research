"""Exact F7 controls for eliminating ternary stars and evaluating binary signs."""

from itertools import combinations, product
from math import prod


def omega(power):
    return 2 ** (power % 3)


def binary_phase(quadratic, word):
    return sum(mask & word == mask for mask in quadratic) % 2


def corrected_star(word, arity, h):
    """Count on actual pin/port/hidden links, before modular normalization."""
    bits = [(word >> i) & 1 for i in range(arity)]
    result = 0
    for hidden in (0, 1):
        cut = h * hidden + sum(hidden ^ b for b in bits)
        cut += (2 * h % 3) * sum(bits)
        cut += 2 * sum(a ^ b for a, b in combinations(bits, 2))
        result += 2 ** cut
    return result % 7


def quadratic(a, b):
    return corrected_star(a | b << 1, 2, 2)


def cubic(a, b, c):
    return (corrected_star(a | b << 1 | c << 2, 3, 2) *
            prod(corrected_star(i, 1, 2) for i in (a, b, c))) % 7


def check_native_gates():
    checked = 0
    for d in range(1, 4):
        for h in range(3):
            for word in range(1 << d):
                spins = [1 + (word >> i & 1) for i in range(d)]
                edges = d + h + 2 * (d * (d - 1) // 2) + d * (2 * h % 3)
                expected = (2 * omega(-edges - h * h - d) *
                            (-1) ** ((h + sum(spins)) % 3 != 0))
                assert corrected_star(word, d, h) == expected % 7
                checked += 1
    for a, b, c in product(range(2), repeat=3):
        assert corrected_star(a, 1, 2) == 2 * (-1) ** a % 7
        assert quadratic(a, b) == 3 * (-1) ** (a * b) % 7
        assert cubic(a, b, c) == 5 * (-1) ** (a * b * c) % 7
        gate_total = 0
        for t, p, q, r in product(range(2), repeat=4):
            gate_total += (corrected_star(t, 1, 2) * quadratic(t, a) * quadratic(t, b) *
                           quadratic(t, c) * cubic(p, a, b) * cubic(q, b, c) * cubic(r, c, a))
        assert gate_total % 7 == 2 * 3 ** 3 * 5 ** 3 * 16 * (a + b + c == 1) % 7
    return checked


def gauss(quadratic, n, frequency=0):
    """Eliminate a quadratic pair as sum_{a,b} (-1)^(ab+pa+qb)."""
    terms = set(quadratic)
    for i in range(n):
        if frequency >> i & 1:
            terms ^= {1 << i}
    remaining = (1 << n) - 1
    factor = 1
    while True:
        pair = next((m for m in terms if m.bit_count() == 2), None)
        if pair is None:
            break
        a = pair & -pair
        b = a ^ pair
        first = [m ^ a for m in terms if m & a and m != pair]
        second = [m ^ b for m in terms if m & b and m != pair]
        terms = {m for m in terms if not m & pair}
        for i in first:
            for j in second:
                terms ^= {i | j}
        remaining ^= pair
        factor *= 2
    if terms - {0}:
        return 0
    return factor * 2 ** remaining.bit_count() * (-1) ** (0 in terms)


def radical(quadratic, n):
    """List all radical vectors for these small control instances."""
    pairs = [m for m in quadratic if m.bit_count() == 2]
    rows = [sum(m ^ (1 << i) for m in pairs if m >> i & 1) for i in range(n)]
    return [v for v in range(1 << n) if not any((r & v).bit_count() % 2 for r in rows)]


def support_test(quadratic, v, z):
    return (binary_phase(quadratic, v) ^ binary_phase(quadratic, 0)) == ((z & v).bit_count() % 2)


def check_fourier():
    n = 3
    monomials = [1 << i for i in range(n)] + [3, 5, 6]
    checked = 0
    for chosen in range(1 << len(monomials)):
        quadratic_terms = {i for j, i in enumerate(monomials) if chosen >> j & 1}
        rad = radical(quadratic_terms, n)
        for fields in product(range(3), repeat=n):
            mask = sum(1 << i for i, h in enumerate(fields) if h)
            direct = sum((-1) ** binary_phase(quadratic_terms, word) *
                         omega(sum(h * (1 + (word >> i & 1)) for i, h in enumerate(fields)))
                         for word in range(1 << n))
            transformed = 0
            for z in range(1 << n):
                if z & ~mask:
                    continue
                g = gauss(quadratic_terms, n, z)
                assert bool(g) == all(support_test(quadratic_terms, v, z) for v in rad)
                unary = prod(omega(h) + (-1) ** (z >> i & 1) * omega(2 * h)
                             for i, h in enumerate(fields) if h)
                transformed += g * unary
            assert transformed % 7 == direct * 2 ** mask.bit_count() % 7
            checked += 1
    return checked


def check_grid():
    edges = [(0, 1), (1, 3), (2, 3), (0, 2)]
    fields = (1, 2, 1, 1)
    for offsets in product((0, 1), repeat=4):
        terms = set()
        for j, ((u, v), d) in enumerate(zip(edges, offsets)):
            aux = 1 << (4 + j)
            terms.update((aux | 1 << u, aux | 1 << v))
            if d:
                terms.add(aux)
        count = 0
        direct = 0
        for field_word in range(16):
            projected = sum((-1) ** binary_phase(terms, field_word | (y << 4)) for y in range(16))
            feasible = all(((field_word >> u ^ field_word >> v) & 1) == d
                           for (u, v), d in zip(edges, offsets))
            assert projected == 16 * feasible
            count += bool(projected)
            weight = omega(sum(h * (1 + (field_word >> i & 1)) for i, h in enumerate(fields)))
            direct += projected * weight
        assert count == (2 if sum(offsets) % 2 == 0 else 0)
        # Replicate each grid interaction from the native unit-link gate tables.
        raw = 0
        for x in product((0, 1), repeat=4):
            factors = []
            for (u, v), d in zip(edges, offsets):
                factors.append(sum(quadratic(y, x[u]) * quadratic(y, x[v]) *
                                   (corrected_star(y, 1, 2) if d else 1) for y in (0, 1)))
            raw += prod(factors) * omega(sum(h * x[i] for i, h in enumerate(fields)))
        assert raw * omega(sum(fields)) % 7 == (3 ** 8 * 2 ** sum(offsets) * direct) % 7


def check_field_bypass():
    for pins in product((-1, 0), repeat=3):
        for mask in range(8):
            edges = [e for j, e in enumerate(combinations(range(3), 2)) if mask >> j & 1]
            raw = rebuilt = 0
            for word in product((0, 1), repeat=3):
                if any(a != -1 and a != b for a, b in zip(pins, word)):
                    continue
                raw += 2 ** sum(word[a] ^ word[b] for a, b in edges)
                rebuilt += prod(sum(omega(y) * quadratic(y, word[a]) * quadratic(y, word[b])
                                    for y in (0, 1)) for a, b in edges)
            assert rebuilt % 7 == raw * (3 ** 3) ** len(edges) % 7


if __name__ == '__main__':
    print(f'{check_native_gates()} raw star signatures and all eight proper exact-one boundary words')
    print(f'{check_fourier()} quadratic-sign and pin-field Walsh-support sums')
    check_grid()
    check_field_bypass()
    print('16 grid charge patterns and 64 arbitrary pinned graph copies with only residual unary fields')
