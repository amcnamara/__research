"""Exact positive-cell, tensor-return, signed circuit and complete native moment controls."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

from full_moment_from_private_field_row_queries import (
    TypeProjection, draw_private, joint_type_prices, moment, multinomial, private_fillings,
    reserve_chart, weak_counts,
)
from microscopic_output_from_signed_row_queries import (
    WalshPacket, native_packet, physical_word, private_fields, signs, summarized_weights,
)
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native


def counts_by_field(raw, fields, labels, alphabet):
    counts = [[0]*alphabet for _ in range(labels)]
    for y, z in zip(raw, fields):
        counts[z][y] += 1
    return tuple(map(tuple, counts))


def walsh(values):
    values = list(values)
    stride = 1
    while stride < len(values):
        for start in range(0, len(values), 2*stride):
            for left in range(start, start+stride):
                a, b = values[left], values[left+stride]
                values[left], values[left+stride] = a+b, a-b
        stride *= 2
    return values


def direct(chart, fields, switches):
    """Enumerate the literal phase queries between two full transforms."""
    words = list(product(range(chart.alphabet), repeat=chart.size))
    seed = [int(counts_by_field(y, fields, len(chart.rows), chart.alphabet) == chart.rows) for y in words]
    coefficients = walsh(seed)
    for index, masks in enumerate(words):
        if sum(bool(m) for m in masks) > chart.cap:
            coefficients[index] = 0
        else:
            queries = [(i, m) for i, m in enumerate(masks) if m]
            queries += [(0, 0)] * (chart.cap-len(queries))
            coefficients[index] *= prod(signs(m, switches[i]) for i, m in queries)
    norm = sum(v*v for v in coefficients)
    assert norm == chart.norm
    result = {word: F(v*v, len(words)*norm) for word, v in zip(words, walsh(coefficients))}
    assert sum(result.values()) == 1
    return result


def projected_readouts():
    rng = Random(104)
    outputs = rotations = 0
    for alphabet, size in ((2,5), (4,4), (8,3)):
        for _ in range(4):
            fields = [rng.randrange(2) for _ in range(size)]
            switches = [rng.randrange(alphabet) for _ in range(size)]
            rows = counts_by_field([rng.randrange(alphabet) for _ in fields], fields, 2, alphabet)
            for cap in range(size+1):
                chart = TypeProjection(rows, cap)
                mass = 0
                for word, prob in direct(chart, fields, switches).items():
                    relative = [x^w for x, w in zip(word, switches)]
                    observed = counts_by_field(relative, fields, 2, alphabet)
                    assert chart.probability(observed) == prob
                    mass += prob * (observed == rows)
                    outputs += 1
                assert mass == chart.return_mass
                for z in range(2):
                    for h in range(cap+1):
                        assert sum(chart.rotation_weights(z, h).values()) == chart.suffix[z][h]
                        rotations += 1
    chart = TypeProjection(((0,0,0,0,0,0,0,6),)*2, 1)
    assert chart.probability(chart.rows) == chart.return_mass == F(85, 8**12)
    return outputs, rotations


def positive_transfer():
    # Each field has a different preferred half of eight letters, with conditional odds 16:1.
    a, m = F(7,10), F(10017,10000)
    ds = (F(7653,10000), F(10692,10000))
    assert all(a*d*d < m for d in ds)
    assert sum((1-a)*d*d/(2*(m-a*d*d)) for d in ds) < 1
    assert ((ds[0]+16*ds[1])/17)**80 * a**11 > m**40
    assert F(9,34) < F(11,40)
    # Independently expand aI+b11', selecting the sites at which the constant term is used.
    comparisons = 0
    for alphabet, rows, a in ((2, ((5,14),), F(1,2)),
                               (2, ((5,14),(14,5)), F(1,2)),
                               (4, ((3,0,3,0),(1,1,1,1)), F(2,5)),
                               (8, ((2,1,0,0,0,0,0,0),(0,0,0,0,1,1,1,0)), F(1,3))):
        n = sum(map(sum, rows))
        b = (1-a)/alphabet
        positive = 1
        for row in rows:
            positive *= sum(prod(comb(k,r) for k,r in zip(row, sizes)) * multinomial(sizes) *
                            a**(sum(row)-sum(sizes)) * b**sum(sizes)
                            for sizes in product(*(range(k+1) for k in row)))
        previous = actual = 0
        for cap in range(n+1):
            retained = TypeProjection(rows, cap).return_mass
            actual += a**cap * (retained-previous)
            previous = retained
            comparisons += 1
        assert previous == 1 and actual == positive
        if alphabet == 2:
            # Rational Perron scaling from x=(1,2), or its reversal, gives k=(5,14).
            eigenvalue_bound = (F(5,4)**5 * F(7,8)**14)**len(rows)
            mode = (comb(19,5)*F(5,19)**5*F(14,19)**14)**len(rows)
            assert mode*eigenvalue_bound <= actual <= eigenvalue_bound
    return comparisons


def joint_costs():
    packet = WalshPacket(((1,3,1,3,1,3,1,3), (4,1,4,1,4,1,4,1)))
    n = 2
    switches = (3,4)
    checked = 0
    for cap in range(n+1):
        prices = joint_type_prices(packet, [0,1], n, cap)
        assert tuple(map(sum, zip(*prices))) == (1,1,1)
        reserve = defaultdict(F)
        total_types = comb(n+15,15)
        for multiplicities in weak_counts(n,16):
            rows = (multiplicities[:8], multiplicities[8:])
            chart = TypeProjection(rows, cap)
            field_counts = tuple(map(sum,rows))
            for fields in product(range(2),repeat=n):
                if tuple(fields.count(i) for i in range(2)) != field_counts:
                    continue
                for raw, prob in direct(chart,fields,switches).items():
                    reserve[fields, raw] += prob / (total_types*multinomial(field_counts))
        for h in range(n+1):
            alpha = F(1,2**h)
            cost = 0
            for fields in product(range(2),repeat=n):
                words = list(product(range(8),repeat=n))
                heights = [prod(packet.heights[z][y] for z,y in zip(fields,raw)) for raw in words]
                coeff = [v if sum(map(bool,masks)) <= cap else 0
                         for v,masks in zip(walsh(heights),words)]
                amp = dict(zip(words,walsh(coeff)))
                normalizer = 8**n * sum(comb(n,j)*packet.zero**(n-j)*packet.nonzero**j
                                        for j in range(cap+1))
                for raw in words:
                    y = tuple(x^w for x,w in zip(raw,switches))
                    target = F(prod(packet.weights[z][v] for z,v in zip(fields,y)),packet.total**n)
                    proposal = (1-alpha)*F(amp[y]**2, normalizer) + alpha*reserve[fields,raw]
                    assert proposal > 0
                    cost += target**2/proposal
                    checked += 1
            assert cost == moment(prices,alpha) >= 1
    return checked


def native_checks(decorated):
    packet = native_packet(decorated)
    groups = summarized_weights(packet, lambda z:private_fields(z,decorated))
    face = sum(F(sum(row),packet.total)*(1-F(1,2**sum(x>0 for x in field)))
               for field,row in groups.items())
    zero = F(sum(groups[(0,0,0)]),packet.total)
    kappa = packet.rate
    t = F(1,2**256)
    assert zero <= 2**16*t < F(1,1000)
    assert kappa*(1-kappa) >= F(1,5)
    assert 0 < face-kappa < F(7,2**128)
    floor = (576986754966,598926380368)[decorated]
    assert F(floor,10**12) < kappa < face < F(floor+1,10**12)
    assert t**9/129600 > F(1,2**2322)
    rare_word = prod(F(groups[z][7],sum(groups[z]))**6 for z in ((1,1,1),(2,2,2)))
    assert rare_word == (1+t)**-18 * (1+t*t)**-18
    assert rare_word**2 / F(85,8**12) > 808_000_000
    field_index = [sum(v*s for v,s in zip(private_fields(z,decorated),(9,3,1)))
                   for z in range(len(packet.weights))]
    rng = Random(2026)
    group_checks = 0
    for z, members in private_fillings(decorated).items():
        mass = sum(w for _,w in members)
        row = groups[tuple((z//d)%3 for d in (9,3,1))]
        for private, w in members:
            for y, v in enumerate(row):
                assert packet.weights[private][y]*mass == w*v
                group_checks += 1
    # Cost after reserve completion on the actual one-row law.  Check all raw/field terms
    # independently from the grouped type-pricing implementation.
    for cap in (0,1):
        prices = joint_type_prices(packet,field_index,1,cap)
        assert tuple(map(sum,zip(*prices))) == (1,1,1)
        alpha = F(1,4)
        cost = 0
        for field, row in groups.items():
            rep = next(i for i, name in enumerate(field_index)
                       if name == sum(v*s for v,s in zip(field,(9,3,1))))
            scale = F(row[7],packet.weights[rep][7])
            for y, v in enumerate(row):
                target = F(v,packet.total)
                main = target if cap else scale*F(packet.coefficients[rep][0]**2,8*packet.zero)
                cost += target**2 / ((1-alpha)*main + alpha/216)
        assert cost == moment(prices,alpha)
    # Draw sign-free completions and check their original clause energies at both anchors.
    printed = 0
    for n in (1,3,11):
        rows, fields = reserve_chart(n,rng)
        assert [sum(row) for row in rows] == [fields.count(z) for z in range(27)]
        switches = [rng.randrange(8) for _ in fields]
        clauses = [tuple((3*i+j+1)*(-1 if w >> j & 1 else 1) for j in range(3))
                   for i,w in enumerate(switches)]
        _, _, blocks = print_native(clauses,decorated)
        for anchor in (0,1):
            private = [draw_private(z,decorated,rng) for z in fields]
            raw = [rng.randrange(8) for _ in fields]
            word = physical_word(raw,private,anchor,decorated)
            for i, block in enumerate(blocks):
                y = raw[i]^switches[i]
                diff = loss(literal_masks(block),word) - loss(literal_masks(block),word ^ ((7^y)<<(3*i)))
                assert diff == sum(d for j,d in enumerate(private_fields(private[i],decorated))
                                   if not y>>j & 1)
                printed += len(block)
    return floor, group_checks, printed


if __name__ == "__main__":
    print("signed projected atoms and rotation totals", *projected_readouts())
    print("tensor return coefficients", positive_transfer())
    print("independent complete mixture atoms",joint_costs())
    for decorated in (False,True):
        print("decorated",decorated,"threshold floor in trillionths, private cells, printed rows",
              *native_checks(decorated))
