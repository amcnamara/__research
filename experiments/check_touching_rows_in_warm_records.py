"""Literal mixed-sheet records, four-history contractions and three-level bounds."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

from check_fusing_crossing_xors_in_warm_loss_records import full_record, magnetization, rounded_up
from check_ordinary_pairs_in_warm_syndrome_preparation import loss_factors, star_rows
from check_preparing_the_warm_xor_loss_record import T, ZERO, add, power, scale
from fusing_crossing_xors_in_warm_loss_records import FusedRecordDecoder, binary_row_blocks, separated_pairs
from ordinary_pairs_in_warm_syndrome_preparation import Star, attach_private_rows, mixed_clauses
from preparing_the_warm_xor_loss_record import parity_weights, xor_masks


def contraction_constants():
    u = Q(1)
    for _ in range(14):
        u = rounded_up(magnetization([u/15]*2 + [u*u/15]*21))
    assert u == Q(1184698, 10**8) and 2*Q(23, 15)**7*u < 1
    p, pure = Q(1, 896), Q(1, 896)
    for _ in range(7):
        pure = rounded_up((23*pure)**2 + 46*p*pure)
    assert pure < Q(1, 65536)
    assert (23*p)*(23*pure) + p*(23*p + 23*pure) < Q(1, 16384)
    a, b, c = Q(3, 5), Q(529, 196), Q(529, 196)
    for _ in range(6):
        a, b, c = (rounded_up(a*(a + 2*max(0, b-a)/23)),
                   rounded_up(Q(23, 14)*(a + max(0, c-a)/23)),
                   rounded_up(Q(23, 14)*a))
    assert max(a, b, c) == Q(114913, 10**8)
    assert 2*Q(23, 14)**7*max(a, b, c) < 1
    return u, pure, (a, b, c)


def spacing_controls():
    cases = 0
    for gap, distance in product(range(2, 36), (0, 1, 2, 8, 16)):
        special = {0, 1, gap+1, gap+2}
        rows = [(i, i+1) if i in special else (i, i+1, 100+i) for i in range(gap+3)]
        expected = ((0, 1), (gap+1, gap+2)) if gap > distance else None
        assert binary_row_blocks(rows, distance) == expected
        assert separated_pairs(rows, distance) == (distance == 0)
        cases += 1
    for rows in (((0, 1), (1, 2), (2, 3)), ((0, 1), (0, 2), (0, 3)),
                 ((0, 1), (1, 0)), ((0, 1), (1, 2), (0, 2))):
        assert binary_row_blocks(rows) is None
    assert binary_row_blocks(((0, 1), (1, 2), (3, 4))) == ((0, 1), (2,))
    return cases + 5


def four_history_controls():
    base, pairs = star_rows()
    extra = [(1, 16, 17), (6, 17, 18)]
    corners = dict(enumerate((1, 3, 0, 7, 2, 5)))
    syndrome_checks = word_checks = 0
    for signs in range(4):
        clauses = mixed_clauses(base+extra, pairs, signs << 7, corners)
        model = FusedRecordDecoder(clauses, allow_touching_pairs=True)
        assert model.certified and model.touching_pairs == ((0, 1),)
        assert not FusedRecordDecoder(clauses).certified
        histories = list(model.pair_histories(model.touching_pairs[0]))
        for context, syndrome in product(range(8), repeat=2):
            found = [i for i, outer, _, _, _ in histories if (outer >> 15) ^ context == syndrome]
            expected = [i+2*j for i, j in product(range(2), repeat=2)
                        if (i + 2*(i ^ j) + 4*j) ^ context == syndrome]
            assert found == expected
            syndrome_checks += 1
        for bits in range(32):
            x = sum(((bits >> i) & 1) << v for i, v in enumerate((0, 5, 15, 16, 17)))
            total = ZERO
            for i, outer, protected, phase, degree in histories:
                assert outer | protected == xor_masks(model.masks, i)
                total = add(total, scale(power(T, degree),
                            phase * (-1)**((x & (outer | protected)).bit_count())))
            loss = sum(((x & mask).bit_count() ^ (signs >> i)) & 1 for i, mask in enumerate(model.masks))
            assert total == loss_factors(2)[loss]
            word_checks += 1
    return syndrome_checks, word_checks


def paired_likelihoods():
    # Enumerate signed (Fourier) and nonnegative (decoding) environments, including hard pins.
    choices = ((1, 0), (0, 1), (2, 3), (5, -2))
    count = 0
    for (left, middle, right), h in product(product(choices, repeat=3), range(8)):
        a, w, b = [(h >> i) & 1 for i in range(3)]
        right_row = tuple((895 if j == 0 else 1)*right[b ^ j] for j in range(2))
        middle_sum = parity_weights((middle, right_row), w)
        for i in range(2):
            prior = 895 if i == 0 else 1
            direct = sum(prior*left[a ^ i]*middle[w ^ i ^ j]*right_row[j] for j in range(2))
            assert direct == prior*left[a ^ i]*middle_sum[i]
            count += 1
    return count


def signed_tree_boundaries():
    rows = ((0, 1), (0, 2), (1, 3, 4), (2, 5, 6), (0, 7, 8))
    masks = [sum(1 << i for i in row) for row in rows]
    count = 0
    for signs, leaves in product(range(32), range(64)):
        coupling = [Q((-1)**((signs >> i) & 1), 15) for i in range(5)]
        spins = [(-1)**((leaves >> i) & 1) for i in range(6)]
        local = [coupling[i+2]*spins[2*i]*spins[2*i+1] for i in range(3)]
        predicted = magnetization((coupling[0]*local[0], coupling[1]*local[1], local[2]))
        weights = [0, 0]
        for internal in range(8):
            x = internal | (leaves << 3)
            weights[internal & 1] += prod(15 + (-1)**(((x & mask).bit_count() ^ (signs >> i)) & 1)
                                          for i, mask in enumerate(masks))
        assert predicted == Q(weights[0]-weights[1], sum(weights))
        count += 1
    return count


def signed_cycle_on_a_star():
    base, pairs = star_rows()
    extra = [(1, 16, 17), (6, 17, 18), (16, 19, 20), (18, 21, 22),
             (19, 21, 23), (20, 22, 23)]
    corners = dict(enumerate((0, 0, 3, 6, 5, 1)))
    model = FusedRecordDecoder(mixed_clauses(base+extra, pairs, 0, corners), allow_touching_pairs=True)
    assert model.touching_pairs == ((0, 1),) and not model.core.independent and not model.certified
    neutral = [i for i in range(1, 64) if not (xor_masks(model.masks, i) & ~model.protected_mask)]
    assert neutral == [63] and xor_masks(model.masks, 63) == 33
    star, = model.stars
    mass = [0]*4
    for word, loss in enumerate(star.losses()):
        mass[(word & 1)+2*((word >> 5) & 1)] += 7**loss * 8**(7-loss)
    correlation = Q(mass[0]-mass[1]-mass[2]+mass[3], sum(mass))
    assert 0 < abs(correlation) < 1
    # Integrate all eight outside bits, then the four weights of the actual star.
    draws = 0
    for signs in range(64):
        joint = 0
        for port in range(4):
            subtotal = 0
            for outside in range(256):
                x = (outside << 15) | (port & 1) | ((port >> 1) << 5)
                loss = sum(((x & mask).bit_count() ^ (signs >> i)) & 1
                           for i, mask in enumerate(model.masks))
                subtotal += 16**(6-loss) * 14**loss
                draws += 1
            assert subtotal == 256*(15**6 + (-1)**(port.bit_count()+signs.bit_count()))
            joint += mass[port]*subtotal
        assert Q(joint, 256*15**6*sum(mass)) == 1 + (-1)**signs.bit_count()*correlation/15**6
    return draws, correlation


def native_patch():
    # Three color positions per row. The first four rows give the center-to-center path.
    rows = [(1, 2, 3), (1, 4, 5), (6, 4, 7), (8, 9, 7)]
    next_site = 10

    def attach(tip, slot):
        nonlocal next_site
        fresh = (next_site, next_site+1)
        next_site += 2
        slots = iter(fresh)
        rows.append(tuple(tip if i == slot else next(slots) for i in range(3)))
        return fresh

    stars = []
    for center in (0, 3):
        arms, hosts = [], []
        for slot, tip in enumerate(rows[center]):
            arms.append(len(rows))
            hosts.append(attach(tip, slot)[0])
        stars.append(Star(center, tuple(arms), tuple(hosts), rows[center]))
    slots = {v: slot for row in rows for slot, v in enumerate(row)}
    degree = Counter(v for row in rows for v in row)
    boundary = []
    for v, slot in slots.items():
        for _ in range(24-degree[v]):
            fresh = attach(v, slot)
            boundary.extend(zip(fresh, (i for i in range(3) if i != slot)))
    for v, slot in boundary:
        attach(v, slot)
    degree = Counter(v for row in rows for v in row)
    assert all(degree[v] == 24 for v in slots)
    assert all(len({(row[i], row[j]) for row in rows}) == len(rows)
               for i, j in ((0, 1), (1, 2), (0, 2)))
    native, pairs = attach_private_rows(rows, stars, len(rows)//16)
    corners = {i: (5*i+3) % 8 for pair in pairs for i in pair}
    rng = Random(715)
    clauses = mixed_clauses(native, pairs, rng.getrandbits(len(native)), corners)
    model = FusedRecordDecoder(clauses, allow_touching_pairs=True)
    assert len(model.stars) == 2 and model.certified and not model.core.bad
    assert len(model.touching_pairs) == 1
    pair, = model.touching_pairs
    assert {model.exterior[i][0] for i in pair} == {rows[1], (4, 6, 7)}
    assert not separated_pairs(model.projected)
    assert len(clauses) == 4*len(native) - 36
    # Exercise every pair history against random stars and actual other exterior errors.
    for trial in range(48):
        errors = sum(1 << i for i in range(len(model.exterior)) if i not in pair and rng.randrange(896) == 0)
        errors |= sum(((trial >> j) & 1) << i for j, i in enumerate(pair))
        symbols = tuple(rng.randrange(1 << 15) for _ in model.stars)
        h = xor_masks(model.masks, errors)
        for word, bits in zip(symbols, model.star_bits):
            h ^= sum(((word >> j) & 1) << v for j, v in enumerate(bits))
        assert model.decode(h) == (errors, symbols)
    return len(rows), len(clauses), sum(len(row) == 2 for row in model.projected), len(slots)


if __name__ == "__main__":
    print("magnetization, pure hard error and scaled soft errors", contraction_constants())
    print("component geometry tests", spacing_controls())
    print("signed translated syndromes and literal five-site Walsh sums", four_history_controls())
    print("four-history likelihood entries", paired_likelihoods())
    print("signed tree boundaries with two touching factors", signed_tree_boundaries())
    print("exterior spin sums and signed star-mask correlation on a closed relation", signed_cycle_on_a_star())
    print("local native rows, printed clauses, binary rows, saturated old sites", native_patch())
    for frame, signs in (([0, 0, 3, 6, 5, 1], 0b101 << 6), ([3, 7, 2, 1, 4, 5], 0b010 << 6)):
        print("complete old words, labeled entries, exterior collision bound, fidelity floor (ppm)",
              full_record([(1, 16, 17), (6, 17, 18)], signs, dict(enumerate(frame)), True,
                          allow_touching_pairs=True))
