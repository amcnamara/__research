"""Exact tree messages, microscopic register overlaps and literal losses at eta=7/8."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb

from preparing_the_warm_xor_loss_record import (
    CoreDecoder, RecordDecoder, default_soft_rounds, dyadic_t, parity_weights, xor_masks)
from signed_pair_summaries_on_affine_sat import clauses_for


# Work in Z[t]/(t^2-30t+1), at its small positive root 15-4 sqrt(14).
ZERO, ONE, T = (0, 0), (1, 0), (0, 1)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def scale(x, k):
    return x[0] * k, x[1] * k


def mul(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c + 30 * b * d


def power(x, n):
    result = ONE
    for _ in range(n):
        result = mul(result, x)
    return result


def sign(x):
    a, b = x[0] + 15 * x[1], -4 * x[1]
    if a * b >= 0:
        return (a + b > 0) - (a + b < 0)
    which = a * a - 14 * b * b
    return ((which > 0) - (which < 0)) * (1 if a > 0 else -1)


def dot(left, right):
    value = ZERO
    for x, y in zip(left, right):
        value = add(value, mul(x, y))
    return value


def walsh(values):
    result = list(values)
    step = 1
    while step < len(result):
        for start in range(0, len(result), 2 * step):
            for i in range(start, start + step):
                a, b = result[i], result[i + step]
                result[i], result[i + step] = add(a, b), add(a, scale(b, -1))
        step *= 2
    return result


def millionths(numerator, denominator):
    low, high = 0, 1_000_001
    while high - low > 1:
        mid = (low + high) // 2
        if sign(add(scale(numerator, 1_000_000), scale(denominator, -mid))) >= 0:
            low = mid
        else:
            high = mid
    return low


def tree_checks():
    p = Fraction(1, 896)
    assert 4 * p * (1-p) > Fraction(1, 225)
    q = sum(comb(23, k) * p ** k * (1-p) ** (23-k) for k in range(1, 24, 2))
    assert q == (1 - (1 - 2*p) ** 23) / 2 and q <= 23*p
    assert (1-p)*q*q + p*(2*q-q*q) <= 575*p*p
    assert 575*p < Fraction(2,3) and p * Fraction(2,3) ** 8 < Fraction(1,16384)
    assert 4 * 16383 * 64**2 < 16384**2 and 4 * 14**2 < 896
    assert Fraction(529, 14 * 64) < Fraction(3,5)
    for size in (1, 2, 100, 1000, 10**25):
        assert 2**default_soft_rounds(size) >= 16 * (2*size-1).bit_length()**2
    controls = 0
    for degree in range(1, 6):
        for pairs in product(((1, 0), (1, 3), (5, 2)), repeat=degree):
            raw = [0, 0]
            for word in product(range(2), repeat=degree):
                value = 1
                for pair, bit in zip(pairs, word):
                    value *= pair[bit]
                raw[sum(word) % 2] += value
            for bit in (0, 1):
                assert parity_weights(pairs, bit) == (raw[bit], raw[bit ^ 1])
                controls += 1
    return controls


def local_retries():
    assert scale(power(add(ONE, scale(T, -1)), 2), 8) == scale(power(add(ONE, T), 2), 7)
    for q in range(1, 201):
        m, unit = dyadic_t(q), 1 << q
        assert sign(add(scale(T, unit), (-m, 0))) >= 0
        assert sign(add((m+1, 0), scale(T, -unit))) > 0
        if q <= 10:
            # Sum accepted flag amplitudes after the ancillary Hadamards.
            counts = [sum(bit == 0 or y < m for y in range(unit)) for bit in (0, 1)]
            assert counts == [unit, m]
            assert Fraction(sum(v*v for v in counts), 2*unit*unit) >= Fraction(1, 2)
    return 200


def cube_rows():
    edges = sorted((u, u ^ (1 << k)) for u in range(8) for k in range(3)
                   if not u & (1 << k))
    return [tuple(i + 1 for i, edge in enumerate(edges) if u in edge) for u in range(8)]


def finite_record(scopes, initial_signs, hard, soft, min_fidelity):
    # Reverse both clause order and literal order before recognizing the public packets.
    clauses = [line[::-1] for line in reversed(clauses_for(scopes, initial_signs))]
    model = RecordDecoder(clauses, hard, soft)
    old_size, count = 1 << len(model.names), len(model.rows)
    packets = tuple(tuple((model.names.index(abs(lit)), lit < 0) for lit in row)
                    for row in clauses)
    powers = [power(T, k) for k in range(count+1)]
    records = defaultdict(list)
    for e in range(1 << count):
        h = xor_masks(model.masks, e)
        records[h].append((e, scale(powers[e.bit_count()], (-1)**((e & model.signs).bit_count()))))
    all_rows, good, unsigned = [ZERO]*old_size, [ZERO]*old_size, [ZERO]*old_size
    q = 12
    dyadic = [dyadic_t(q)**k * (1 << q)**(count-k) for k in range(count+1)]
    good_dyadic = [ZERO]*old_size
    garbage = set()
    total, miss = ZERO, ZERO
    for h, entries in records.items():
        guessed = model.decode(h)
        for e, value in entries:
            label = (e ^ guessed, h)
            assert label not in garbage
            garbage.add(label)
            total = add(total, mul(value, value))
            all_rows[h] = add(all_rows[h], value)
            unsigned[h] = add(unsigned[h], powers[e.bit_count()])
            if e == guessed:
                good[h] = value
                good_dyadic[h] = (dyadic[e.bit_count()] * (-1)**((e & model.signs).bit_count()), 0)
            else:
                miss = add(miss, mul(value, value))
        if len(model.core.good) == 8 and hard == 1 and soft == 0:
            for e, _ in entries:
                if sum((e >> i) & 1 for i in model.core_indices) <= 1:
                    assert guessed == e
    expected_total = power(add(ONE, mul(T, T)), count)
    assert total == expected_total and add(dot(good, good), miss) == total
    collision = add(dot(unsigned, unsigned), scale(total, -1))
    per_relation = ZERO
    for d, _ in records[0]:
        if d:
            k = d.bit_count()
            per_relation = add(per_relation, mul(power(scale(T, 2), k),
                                                  power(add(ONE, mul(T, T)), count-k)))
    assert collision == per_relation and sign(collision) > 0
    omitted = [add(a, scale(b, -1)) for a, b in zip(all_rows, good)]
    assert sign(add(add(miss, collision), scale(dot(omitted, omitted), -1))) >= 0

    syndrome_norm, inner = dot(all_rows, all_rows), dot(good, all_rows)
    literal = []
    factor = [mul(power(add(ONE, T), count-k), power(add(ONE, scale(T, -1)), k))
              for k in range(count+1)]
    for x in range(old_size):
        loss = sum(all(((x >> v) & 1) == negative for v, negative in clause) for clause in packets)
        assert loss == model.loss(x)
        literal.append(factor[loss])
    assert walsh(all_rows) == literal
    zero_old = walsh(good)
    direct_inner, direct_norm = dot(zero_old, literal), dot(literal, literal)
    assert direct_inner == scale(inner, old_size) and direct_norm == scale(syndrome_norm, old_size)
    numerator, denominator = mul(inner, inner), mul(total, syndrome_norm)
    assert mul(mul(direct_inner, direct_inner), denominator) == mul(
        numerator, scale(mul(total, direct_norm), old_size))
    assert sign(add(scale(numerator, min_fidelity.denominator),
                    scale(denominator, -min_fidelity.numerator))) > 0
    assert sign(add(denominator, scale(numerator, -1))) > 0
    dyadic_mass = ((1 << (2*q)) + dyadic_t(q)**2)**count
    mixed_inner = dot(walsh(good_dyadic), literal)
    mixed_num, mixed_den = mul(mixed_inner, mixed_inner), scale(direct_norm, dyadic_mass*old_size)
    exact, compiled = millionths(numerator, denominator), millionths(mixed_num, mixed_den)
    assert compiled * min_fidelity.denominator >= min_fidelity.numerator * 1_000_000
    return old_size, len(garbage), len(model.core.good), len(model.core.bad), exact, compiled


def mixed_decoder():
    # An independent cyclic pair, a long tail and a tree component exercise both stages.
    rows = [(0, 1, 2), (0, 1, 3)]
    tail = 3
    for k in range(6):
        rows.append((tail, 4+2*k, 5+2*k))
        tail = 5+2*k
    rows.append((16, 17, 18))
    decoder = CoreDecoder(rows, 1, 1)
    assert decoder.independent and decoder.good and decoder.bad
    for e in range(1 << len(rows)):
        assert decoder.decode(xor_masks(decoder.masks, e)) == e
    return len(decoder.good), len(decoder.bad), 1 << len(rows)


def prepared_sectors(model, unit, numerator):
    """Unnormalized old-word states, kept separate by their actual uncleared row bits."""
    size, count = 1 << len(model.names), len(model.rows)
    sectors = defaultdict(lambda: [ZERO]*size)
    for e in range(1 << count):
        h = xor_masks(model.masks, e)
        g = e ^ model.decode(h)
        width = e.bit_count()
        amplitude = (-1)**((e & model.signs).bit_count()) * numerator**width * unit**(count-width)
        sectors[g][h] = add(sectors[g][h], (amplitude, 0))
    return {g: [a for a, _ in walsh(values)] for g, values in sectors.items()}


def exact_balanced_readout():
    scopes = [(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 5, 6), (1, 7, 8), (4, 9, 10)]
    translation = 0b0100110101
    shift_signs = sum((sum((translation >> (v-1)) & 1 for v in row) % 2) << i
                      for i, row in enumerate(scopes))
    dark_entries = translated = probabilities = 0
    for signs in (0, 1, 9, 33):
        model = RecordDecoder(clauses_for(scopes, signs))
        shifted = RecordDecoder(clauses_for(scopes, signs ^ shift_signs))
        loss = [model.loss(x) for x in range(1 << len(model.names))]
        parity = sum((model.signs >> i) & 1 for i in model.core_indices) % 2
        first, second = (1 << v for _, v in model.private)
        exterior = [x for x in range(len(loss)) if not x & (first | second)]
        for unit, numerator in ((4096, dyadic_t(12)), (32, 1), (1, 0)):
            sectors = prepared_sectors(model, unit, numerator)
            others = prepared_sectors(shifted, unit, numerator)
            balanced, mass = 0, 0
            for g, amps in sectors.items():
                assert others[g] == [amps[x ^ translation] for x in range(len(loss))]
                assert all(shifted.loss(x) == loss[x ^ translation] for x in range(len(loss)))
                translated += len(loss)
                mass += sum(a*a for a in amps)
                for base in exterior:
                    four = (base, base | first, base | second, base | first | second)
                    for v in {loss[x] for x in four}:
                        a, b, c, d = (amps[x] if loss[x] == v else 0 for x in four)
                        amplitudes = (a-b+c-d, a+b-c-d)
                        if v % 2 != parity:
                            assert amplitudes == (0, 0)
                            dark_entries += 2
                        balanced += sum(v*v for v in amplitudes)
            p = Fraction((unit-numerator)**2, (unit-numerator)**2 + (unit+numerator)**2)
            assert Fraction(balanced, 4*mass) == ((1-p)**2 + p*p) / 2
            probabilities += 1
    return probabilities, dark_entries, translated


if __name__ == "__main__":
    print("parity weights, dyadic precisions, mixed good/bad/errors:", tree_checks(), local_retries(),
          mixed_decoder())
    cube = cube_rows()
    four = [(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 5, 6), (1, 7, 8)]
    counts = Counter()
    for scopes, signs, hard, soft, floor in [
            (cube, 0, 1, 0, Fraction(999, 1000)), (cube, 7, 0, 1, Fraction(999, 1000)),
            (cube + [(1, 13, 14)], 257, 1, 0, Fraction(999, 1000)),
            (four, 0, 8, None, Fraction(99, 100)), (four, 5, 8, None, Fraction(99, 100)),
            (four, 17, 8, None, Fraction(99, 100))]:
        old, errors, good, bad, exact, compiled = finite_record(scopes, signs, hard, soft, floor)
        counts.update({"old words": old, "garbage/syndrome atoms": errors, "full fidelities": 1})
        assert (good, bad) == ((8, 0) if len(scopes) >= 8 else (0, 4))
        print("rows/signing, good/bad, ideal-row/dyadic joint fidelity (floored ppm):",
              len(scopes), signs, good, bad, exact, compiled)
    print(dict(counts))
    print("exact balanced probabilities, forbidden shell entries, translated amplitudes:",
          exact_balanced_readout())
