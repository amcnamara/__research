"""Exact microscopic checks of grouped and independent emission from overlapping OR clauses."""

from collections import Counter
from fractions import Fraction
from itertools import product

from check_preparing_the_warm_xor_loss_record import (
    ONE, T, ZERO, add, dot, millionths, mul, power, scale, sign, walsh)
from ordinary_pairs_in_warm_syndrome_preparation import (
    attach_private_rows, fourier_loss_counts, local_losses, mixed_clauses, pack_stars, printed_terms)


ETA = Fraction(7, 8)
SAT, FAIL = add(ONE, T), add(ONE, scale(T, -1))


def loss_factors(count):
    return [mul(power(SAT, count-k), power(FAIL, k)) for k in range(count+1)]


def signed_clause(scope, forbidden):
    return tuple(-v if forbidden >> j & 1 else v for j, v in enumerate(scope))


def emitted(clauses, sites):
    values = loss_factors(len(clauses))
    result = []
    for coeff in fourier_loss_counts(clauses, sites):
        row = ZERO
        for k, n in enumerate(coeff):
            row = add(row, scale(values[k], n))
        result.append(row)
    return result


def pair_symbols(frame):
    a, b = frame
    first, second = signed_clause((1, 2, 3), a), signed_clause((2, 4, 5), b)
    grouped = emitted((first, second), range(1, 6))
    left, right = emitted((first,), (1, 2, 3)), emitted((second,), (2, 4, 5))
    independent = [[mul(left[(h & 7) ^ (c << 1)], right[((h >> 3) << 1) | c])
                    for h in range(32)] for c in range(2)]
    assert all(add(x, y) == scale(group, 2) for x, y, group in zip(*independent, grouped))
    return (first, second), grouped, independent


def exact_overlap(sectors, literal, factor):
    """Clear the largest-amplitude tuple at each syndrome and trace all actual garbage."""
    count, size = len(sectors), len(literal)
    ideal, actual = [ZERO]*size, [[ZERO]*size for _ in range(count)]
    total = ZERO
    for h in range(size):
        raw = [row[h] for row in sectors]
        winner, best = 0, ZERO
        for i, value in enumerate(raw):
            weight = mul(value, value)
            if sign(add(weight, scale(best, -1))) > 0:
                winner, best = i, weight
            ideal[h] = add(ideal[h], value)
            total = add(total, weight)
        for i, value in enumerate(raw):
            actual[i ^ winner][h] = value
    assert walsh(ideal) == [scale(x, factor) for x in literal]
    target_mass = dot(ideal, ideal)
    numerator = ZERO
    for row in actual:
        inner = dot(row, ideal)
        assert scale(inner, size) == scale(dot(walsh(row), literal), factor)
        numerator = add(numerator, mul(inner, inner))
    denominator = mul(total, target_mass)
    assert sign(add(denominator, scale(numerator, -1))) >= 0
    return numerator, denominator


def response(values, bit):
    return dot(values, [values[x ^ bit] for x in range(len(values))]), dot(values, values)


def pair_controls():
    fidelities, biases = [], []
    order = Counter()
    for frame in product(range(8), repeat=2):
        clauses, grouped, independent = pair_symbols(frame)
        loss = local_losses(clauses, range(1, 6))
        literal = [loss_factors(2)[k] for k in loss]
        gnum, gden = exact_overlap([grouped], literal, 32)
        assert gnum == gden
        num, den = exact_overlap(independent, literal, 64)
        assert sign(add(den, scale(num, -1))) > 0
        fidelities.append(millionths(num, den))
        weights = [ETA**k for k in loss]
        bias = sum(w*(-1)**(x & 1) for x, w in enumerate(weights)) / sum(weights)
        assert abs(bias) >= Fraction(7, 512)
        biases.append(abs(bias))
        per_clause = [loss_factors(1)[k] for k in local_losses(clauses[:1], (1, 2, 3))]
        a, b = response(literal, 1)
        c, d = response(per_clause, 1)
        order[sign(add(mul(c, b), scale(mul(a, d), -1)))] += 1
    assert set(order) == {-1, 1}
    return min(fidelities), max(fidelities), min(biases), max(biases), dict(order)


def star_rows():
    rows = [row for base in (0, 5, 10) for row in
            ((1+base, 2+base, 3+base), (2+base, 4+base, 5+base))]
    return rows + [(1, 6, 11)], ((0, 1), (2, 3), (4, 5))


def literal_counts(clauses, n):
    masks = []
    for clause in clauses:
        support = sum(1 << (abs(v)-1) for v in clause)
        corner = sum(1 << (-v-1) for v in clause if v < 0)
        masks.append((support, corner))
    return [sum((x & s) == c for s, c in masks) for x in range(1 << n)]


def star_amplitudes(frames, center, grouped):
    tables = []
    for frame in frames:
        _, merged, independent = pair_symbols(frame)
        tables.append([merged] if grouped else independent)
    rows = []
    for local in product(*tables):
        for e in range(2):
            ext = scale(T, (-1)**center) if e else ONE
            rows.append([mul(mul(local[0][(h & 31) ^ e], local[1][((h >> 5) & 31) ^ e]),
                             mul(local[2][(h >> 10) ^ e], ext)) for h in range(1 << 15)])
    return rows


def one_star_overlap(frames, center, grouped):
    rows, pairs = star_rows()
    forbidden = {2*i + j: v for i, frame in enumerate(frames) for j, v in enumerate(frame)}
    clauses = mixed_clauses(rows, pairs, center << 6, forbidden)
    found, retained = printed_terms([row[::-1] for row in reversed(clauses)])
    assert len(found) == 3 and retained == (((1, 6, 11), center),)
    factors = loss_factors(7)
    literal = [factors[v] for v in literal_counts(clauses, 15)]
    sectors = star_amplitudes(frames, center, grouped)
    factor = (32 if grouped else 64)**3
    num, den = exact_overlap(sectors, literal, factor)
    deficit = add(den, scale(num, -1))
    assert sign(deficit) > 0
    bits = 0
    while sign(add(scale(deficit, 1 << bits), scale(den, -1))) < 0:
        bits += 1
    return millionths(num, den), bits, sum(map(len, sectors))


def averaged_star(frames, central_bit):
    """Average two background signs both freely and from literal planted assignments."""
    rows, pairs = star_rows()
    rows += [(1, 8, 14), (5, 7, 13)]
    forbidden = {2*i+j: v for i, frame in enumerate(frames) for j, v in enumerate(frame)}
    masks = [sum(1 << (v-1) for v in row) for row in rows]
    planted = Counter()
    for x in range(1 << 15):
        charges = [(x & m).bit_count() % 2 for m in masks]
        if charges[6] != central_bit or any(charges[i] == f.bit_count() % 2 for i, f in forbidden.items()):
            continue
        planted[charges[7] + 2*charges[8]] += 1
    assert len(planted) == 4 and len(set(planted.values())) == 1
    moments, factors = [], loss_factors(9)
    for background in range(4):
        clauses = mixed_clauses(rows, pairs, (central_bit << 6) | (background << 7), forbidden)
        native = [factors[v] for v in literal_counts(clauses, 15)]
        moments.append(response(native, 1))
    total_num, total_den = ZERO, ZERO
    for a, b in moments:
        total_num, total_den = add(total_num, a), add(total_den, b)

    mus = []
    for frame in frames:
        clauses, _, _ = pair_symbols(frame)
        weights = [ETA**k for k in local_losses(clauses, range(1, 6))]
        mus.append(sum(w*(-1)**(x & 1) for x, w in enumerate(weights)) / sum(weights))
    central = 1 + Fraction((-1)**central_bit, 15) * mus[0]*mus[1]*mus[2]
    arm, _, _ = pair_symbols(frames[0])
    native_arm = [loss_factors(2)[k] for k in local_losses(arm, range(1, 6))]
    a, b = response(native_arm, 1)
    # Two retained XOR rows touch the probe. Each contributes 4 sqrt(14)/15.
    rho2 = Fraction(224, 225)
    prefactor = rho2 / central
    expected_num = scale(a, prefactor.numerator)
    expected_den = scale(b, prefactor.denominator)
    assert mul(total_num, expected_den) == mul(total_den, expected_num)
    assert all(n > 0 for n in planted.values())
    return len(planted), sum(planted.values()), (1 << 15)*len(moments)


def degree_24_packing():
    side = 768
    rows = tuple((1+i, 1+side+(i+a) % side, 1+2*side+(i+2*a) % side)
                 for i in range(side) for a in range(24))
    assert set(Counter(v for row in rows for v in row).values()) == {24}
    assert all(len({(row[i], row[j]) for row in rows}) == len(rows)
               for i, j in ((0, 1), (1, 2), (0, 2)))
    stars = pack_stars(rows, 5)
    assert len(stars) == 5
    full, pairs = attach_private_rows(rows, stars, len(rows)//16)
    forbidden = {i: (3*i+1) % 8 for pair in pairs for i in pair}
    clauses = mixed_clauses(full, pairs, 0, forbidden)
    packets, retained = printed_terms(clauses)
    assert len(packets) == 3*len(stars) and len(retained) == len(full)-6*len(stars)
    assert len(clauses) == 4*len(full)-18*len(stars)
    probes = {star.tips[0] for star in stars}
    assert all(len(probes & set(row)) <= 1 for row, _ in retained)
    assert len({v for packet in packets for v in packet.sites}) == 5*len(packets)
    pivots = {}
    anchors = set(forbidden) | {star.center for star in stars}
    for i in anchors:
        mask = sum(1 << v for v in full[i])
        while mask and mask.bit_length() in pivots:
            mask ^= pivots[mask.bit_length()]
        assert mask
        pivots[mask.bit_length()] = mask
    # The a=0 triples identify each column's three copies, and a=1 connects successors.
    for i in range(side):
        assert rows[24*i] == (1+i, 1+side+i, 1+2*side+i)
        assert rows[24*i+1][1] == rows[24*((i+1) % side)][1]
    return len(rows), len(clauses), len(packets), len(probes)


if __name__ == "__main__":
    print("64 complete OR-pair frames: independent fidelity floors, tip bias, both response orders:",
          pair_controls())
    frames = ((0, 0), (3, 6), (5, 1))
    for grouped in (True, False):
        print("full 15-bit record, grouped, fidelity floor (ppm), deficit ceiling bits, labeled amplitudes:",
              grouped, one_star_overlap(frames, 0, grouped))
    for central_bit in (0, 1):
        print("four-background averages, planted words, literal reads:", averaged_star(frames, central_bit))
    print("regular core rows, printed clauses, OR pairs, independent probes:", degree_24_packing())
