"""Exact cavity, decoder, Fourier and printed-word checks for fused 15-site stars."""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod

from check_ordinary_pairs_in_warm_syndrome_preparation import (
    SAT, literal_counts, loss_factors, star_rows)
from check_preparing_the_warm_xor_loss_record import (
    ONE, T, ZERO, add, dot, millionths, mul, power, scale, sign, walsh)
from fusing_crossing_xors_in_warm_loss_records import FusedRecordDecoder, separated_pairs
from ordinary_pairs_in_warm_syndrome_preparation import mixed_clauses
from preparing_the_warm_xor_loss_record import xor_masks


def rounded_up(x):
    unit = 10**8
    return Q(-(-unit*x.numerator//x.denominator), unit)


def magnetization(messages):
    value = Q(0)
    for message in messages:
        value = (value+message)/(1+value*message)
    return value


def constants():
    u = Q(1)
    for _ in range(12):
        u = rounded_up(magnetization([u/15] + [u*u/15]*22))
    assert u < Q(1, 8)
    linear = Q(23,15)
    assert max(linear**3, Q(22,15)*linear**2 + linear/15) < 4
    p, pure = Q(1,896), Q(1,65536)
    assert ((2*529*p/3 + 46*p) < Q(1,2)
            and Q(2,3)*p/64 < pure
            and (23*p)*(23*pure) + p*(23*p+23*pure) < Q(1,16384))
    normal, defect = Q(3,5), Q(529,196)
    for _ in range(3):
        normal, defect = (rounded_up(normal*(normal+max(0,defect-normal)/23)),
                          rounded_up(23*normal/14))
    assert max(normal, defect) < Q(3,10) and Q(529,196)*Q(3,10) < Q(82,100)
    return u, normal, defect


def tree_boundaries():
    rows = ((0,1), (0,2,3), (1,4,5), (2,6,7), (3,8,9))
    masks = [sum(1 << v for v in row) for row in rows]
    tests = 0
    for signs, boundary in product(range(32), range(64)):
        spins = [(-1)**(boundary >> i & 1) for i in range(6)]
        couplings = [Q((-1)**(signs >> i & 1),15) for i in range(5)]
        m = [couplings[i+2]*spins[2*i]*spins[2*i+1] for i in range(3)]
        predicted = magnetization((couplings[0]*m[0], couplings[1]*m[1]*m[2]))
        weight = [0, 0]
        for internal in range(16):
            word = (boundary << 4) | internal
            value = prod(15 + (-1)**(((word & mask).bit_count() + (signs >> i)) % 2)
                         for i, mask in enumerate(masks))
            weight[internal & 1] += value
        assert predicted == Q(weight[0]-weight[1], sum(weight))
        tests += 1
    return tests


def partition_prefixes():
    rows = ((0,1), (1,2,3), (2,3,4), (0,4))
    masks = [sum(1 << v for v in row) for row in rows]
    tests = 0
    for order in permutations(range(4)):
        current = [1]*32
        for k, i in enumerate(order, 1):
            previous = sum(current)
            corr = sum(w*(-1)**((x & masks[i]).bit_count()) for x, w in enumerate(current))
            current = [w*(15+(-1)**((x & masks[i]).bit_count())) for x, w in enumerate(current)]
            assert Q(sum(current), 15*previous) == 1+Q(corr, 15*previous)
            active_masks = [masks[t] for t in order[:k]]
            enumerator = sum(Q(1,15)**a.bit_count() for a in range(1 << k)
                             if not xor_masks(active_masks, a))
            assert enumerator == Q(sum(current),32*15**k)
            tests += 1
    assert enumerator == 1+Q(1,15**4)
    return tests


def spacing_and_messages():
    for length in range(1, 35):
        rows = [(i, i+1) if i in (0,length) else (i, i+1, 100+i)
                for i in range(length+1)]
        for radius in (1, 2, 8, 16):
            assert separated_pairs(rows, radius) == (length > radius)
    base, pairs = star_rows()
    extra = [(1,16,17), (16,18,19), (17,20,21)]
    model = FusedRecordDecoder(mixed_clauses(base+extra, pairs, 0, {i:i for i in range(6)}))
    assert model.certified and model.core.good == (0,) and len(model.private) == 2
    tests = 0
    for errors in range(8):
        for symbol in range(0, 1 << 15, 127):
            h = xor_masks(model.masks, errors) ^ symbol
            assert model.decode(h) == (errors, (symbol,))
            tests += 1
    return tests


def full_record(extra, signs, forbidden, certified, *, allow_touching_pairs=False):
    base, pairs = star_rows()
    clauses = mixed_clauses(base+extra, pairs, signs, forbidden)
    model = FusedRecordDecoder([clause[::-1] for clause in reversed(clauses)],
                               allow_touching_pairs=allow_touching_pairs)
    assert model.certified == certified and len(model.stars) == 1
    star = model.stars[0]
    coeff = []
    for a, b in star.coefficients():
        # 4(a+b sqrt(14))=4a+15b-bt in the independent reference ring.
        x, y = mul((4*a+15*b,-b), power(SAT,7))
        assert x % 4**8 == y % 4**8 == 0
        coeff.append((x//4**8, y//4**8))
    star_size = 1 << 15
    table = loss_factors(7)
    literal_star = [table[k] for k in star.losses()]
    assert walsh(coeff) == [scale(v,star_size) for v in literal_star]
    ext_signs = sum(s << i for i, (_,s) in enumerate(model.exterior))
    amplitudes = [scale(power(T,e.bit_count()), (-1)**((ext_signs & e).bit_count()))
                  for e in range(1 << len(extra))]
    row_moves = [xor_masks(model.masks, e) for e in range(len(amplitudes))]
    outside = set(move >> 15 for move in row_moves)
    total = mul(dot(coeff,coeff), dot(amplitudes,amplitudes))
    ideal_mass, absolute, inner = ZERO, ZERO, [ZERO]*len(amplitudes)
    labeled = 0
    for outer in sorted(outside):
        choices = [e for e, move in enumerate(row_moves) if move >> 15 == outer]
        guessed, (correction,) = model.decode(outer << 15)
        assert correction == row_moves[guessed] % star_size
        for z in range(star_size):
            hs = (outer << 15) | z
            assert model.decode(hs) == (guessed, (z ^ correction,))
            terms = [mul(amplitudes[e], coeff[z ^ (row_moves[e] % star_size)]) for e in choices]
            ideal = ZERO
            for term in terms:
                ideal = add(ideal, term)
            ideal_mass = add(ideal_mass, mul(ideal,ideal))
            for e, term in zip(choices,terms):
                inner[e ^ guessed] = add(inner[e ^ guessed],mul(term,ideal))
            for i in range(len(terms)):
                for j in range(i):
                    cross = mul(terms[i],terms[j])
                    absolute = add(absolute,scale(cross,2*sign(cross)))
            labeled += len(choices)
    limit = sum(Q(1,15)**e.bit_count() for e in range(1,len(amplitudes)) if row_moves[e] >> 15 == 0)
    assert sign(add(scale(total,limit.numerator), scale(absolute,-limit.denominator))) >= 0
    numerator, denominator = dot(inner,inner), mul(ideal_mass,total)
    assert sign(add(denominator,scale(numerator,-1))) >= 0
    if certified:
        assert not limit and absolute == ZERO and numerator == denominator
    else:
        assert limit == Q(1,225) and sign(absolute) > 0 and numerator != denominator
    literal = literal_counts(clauses, len(model.names))
    local = loss_factors(7+len(extra))
    characteristics = walsh(amplitudes)
    for word, loss in enumerate(literal):
        charges = sum(((word & mask).bit_count() % 2) << i for i, mask in enumerate(model.masks))
        assert mul(literal_star[word % star_size],characteristics[charges]) == local[loss]
    physical_mass = ZERO
    for loss, count in Counter(literal).items():
        physical_mass = add(physical_mass,scale(mul(local[loss],local[loss]),count))
    assert scale(physical_mass,star_size**2) == scale(ideal_mass,len(literal))
    return len(literal), labeled, limit, millionths(numerator,denominator)


if __name__ == "__main__":
    print("rational cavity and two-type bounds", constants())
    print("fixed signed tree boundaries", tree_boundaries())
    print("exact partition insertions", partition_prefixes())
    print("decoded tree/private star symbols", spacing_and_messages())
    for exterior, certified in (([(1,16,17),(16,17,18)], True),
                                ([(1,16,17),(6,16,17)], False)):
        for frame, signs in (([0,0,3,6,5,1], 0b101 << 6), ([3,7,2,1,4,5], 0b010 << 6)):
            print("certified, literal words, labeled amplitudes, exterior bound, fidelity floor (ppm)",
                  certified, full_record(exterior, signs, dict(enumerate(frame)), certified))
