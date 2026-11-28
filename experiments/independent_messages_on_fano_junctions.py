"""Enclose optimal independent-port costs on a native circulant of three-lead junctions."""

from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_three_lead_native_fano_junctions import BITS, T, TRIPLES, balanced_h, printed_network


KERNEL = dict(zip(TRIPLES, (2285137985, 54558977, 86564993, 2421185,
                             86564993, 2421185, 2421185, 74498)))


def entry(a, b, d):
    return (64 if a else 1)*KERNEL[a, b, d]


def control(n):
    rows, model = printed_network(n)
    ports = model.ports
    assert len(rows) == 456*n
    assert all(model.fields[v][1] == 64*model.fields[v][0] for v in ports)
    for i, f in enumerate(model.junctions):
        expected = (ports[i], ports[(i+1)%n], ports[(i+3)%n])
        assert set(f.ports) == set(expected)
        for p in TRIPLES:
            key = f.key(dict(zip(expected, p)))
            assert f.table[key]*KERNEL[0, 0, 0] == KERNEL[p]*f.table[0, 0, 0]
    m = ((T, 1), (T, T))
    for p in TRIPLES:
        assert KERNEL[p] == (1 << 30)*sum(balanced_h(*x)*prod(m[a][b] for a, b in zip(p, x))
                                         for x in TRIPLES)
    cross = [F(KERNEL[0, 0, z]*KERNEL[1, 1, z], KERNEL[0, 1, z]*KERNEL[1, 0, z]) for z in BITS]
    assert max(cross) < F(3, 4)
    lo, hi = 64*F(4, 193)**3, 64*F(4, 67)**3
    assert lo > F(1, 1800) and hi < F(1, 70)
    assert (1+hi)**4 < 2
    words = list(product(BITS, repeat=n))
    exact = [prod(entry(p[i], p[(i+1)%n], p[(i+3)%n]) for i in range(n)) for p in words]
    for p, weight in zip(words, exact):
        assert model.weight(dict(zip(ports, p)))*exact[0] == weight*model.weight(dict.fromkeys(ports, 0))
    return words, exact


def two_pair_controls():
    _, model = printed_network(16)
    rng = Random(14403)
    same_packet = [next(k for k in model.junctions[i].star.contacts if len(k) == 2) for i in (0, 8)]
    pairs = ((model.ports[0], model.ports[1]), (model.ports[8], model.ports[9]))
    sites = {x for f in model.junctions for x in f.star.scope}
    def wire_mass(x):
        return prod(s.table[tuple(x[v] for v in s.scope)] for s in model.stars)
    tests = 0
    for keep, scope, weight, cutoff in ((pairs, model.ports, model.weight, F(3, 4)),
                                        (same_packet, sites, wire_mass, F(1, 4))):
        for _ in range(12):
            x = {v: rng.randrange(2) for v in scope}
            values = {}
            for a, b, c, d in product(BITS, repeat=4):
                x.update(zip((*keep[0], *keep[1]), (a, b, c, d)))
                values[a, b, c, d] = weight(x)
            for key, mass in values.items():
                a, b, c, d = key
                assert values[0, 0, 0, 0]*mass == values[a, b, 0, 0]*values[0, 0, c, d]
            for a, b in product(BITS, repeat=2):
                cross = values[0, 0, a, b]*values[1, 1, a, b]/(values[0, 1, a, b]*values[1, 0, a, b])
                assert cross < cutoff
                if keep is same_packet:
                    assert cross == balanced_h(0, 0, 0)*balanced_h(0, 0, 1)/balanced_h(0, 1, 0)**2
            tests += len(values)
    return tests


def diagonal_masses(n, q, rounding):
    """Return the two partial traces with one dispersed port fixed, rounding every positive term."""
    with localcontext() as ctx:
        ctx.prec, ctx.Emax, ctx.Emin, ctx.rounding = 68, 999999999, -999999999, rounding
        matrix = [[Decimal(0) for _ in TRIPLES] for _ in TRIPLES]
        for j, (a, b, c) in enumerate(TRIPLES):
            for d in BITS:
                z = F(entry(a, b, d))
                if q is not None:
                    z = z*z/q[a]
                matrix[j][TRIPLES.index((b, c, d))] = Decimal(z.numerator)/Decimal(z.denominator)
        def multiply(left, right):
            return [[sum(x*y for x, y in zip(row, col)) for col in zip(*right)] for row in left]
        power = [[int(i == j) for j in range(8)] for i in range(8)]
        while n:
            if n % 2:
                power = multiply(power, matrix)
            n //= 2
            if n:
                matrix = multiply(matrix, matrix)
        return [sum(power[i][i] for i, word in enumerate(TRIPLES) if word[0] == a) for a in BITS]


def mean_bounds(low, high):
    result = []
    for rounding, numerator, other in ((ROUND_FLOOR, low[1], high[0]), (ROUND_CEILING, high[1], low[0])):
        with localcontext() as ctx:
            ctx.prec, ctx.Emax, ctx.Emin = 66, 999999999, -999999999
            ctx.rounding = ROUND_CEILING if rounding == ROUND_FLOOR else ROUND_FLOOR
            denominator = numerator+other
            ctx.rounding = rounding
            result.append(numerator/denominator)
    return tuple(result)


def cost_bounds(n, low, high, lo, hi):
    bounds = []
    for rounding, denominator, q in ((ROUND_FLOOR, high, (1-lo, hi)), (ROUND_CEILING, low, (1-hi, lo))):
        with localcontext() as ctx:
            ctx.prec, ctx.Emax, ctx.Emin = 66, 999999999, -999999999
            ctx.rounding = ROUND_CEILING if rounding == ROUND_FLOOR else ROUND_FLOOR
            total = sum(denominator)
            ctx.rounding = rounding
            mass = sum(diagonal_masses(n, q, rounding))
            bounds.append(mass/total/total)
    return tuple(bounds)


def product_costs(n):
    low, high = [diagonal_masses(n, None, r) for r in (ROUND_FLOOR, ROUND_CEILING)]
    mean = mean_bounds(low, high)
    marginal_cost = cost_bounds(n, low, high, *map(F, mean))
    lo, hi = F(0), F(1)
    for _ in range(52):
        mid = (lo+hi)/2
        mass_bounds = [diagonal_masses(n, (1-mid, mid), r) for r in (ROUND_FLOOR, ROUND_CEILING)]
        left, right = map(F, mean_bounds(*mass_bounds))
        if mid < left:
            lo = mid
        elif mid > right:
            hi = mid
        else:
            raise ArithmeticError("the derivative interval at this midpoint contains zero")
    return mean, marginal_cost, (lo, hi), cost_bounds(n, low, high, lo, hi)


if __name__ == "__main__":
    words, weights = control(8)
    print("Port and shared-wire exterior tests on two separated pairs", two_pair_controls(), flush=True)
    mass = sum(weights)
    p = F(sum(w for w, bits in zip(weights, words) if bits[0]), mass)
    literal = sum(F(w, mass)**2/prod(p if b else 1-p for b in bits) for w, bits in zip(weights, words))
    for n in (8, 128, 1048576, 16777216):
        mean, marginal, q, optimum = product_costs(n)
        if n == 8:
            assert F(mean[0]) <= p <= F(mean[1])
            assert F(marginal[0]) <= literal <= F(marginal[1])
        assert 1 < optimum[0] <= optimum[1] < marginal[0] <= marginal[1]
        if n == 1048576:
            assert Decimal("1.88995") < optimum[0] <= optimum[1] < Decimal("1.88996")
            assert Decimal("1.89028") < marginal[0] <= marginal[1] < Decimal("1.89029")
        if n == 16777216:
            assert 26498 < optimum[0] <= optimum[1] < 26499
            assert 26572 < marginal[0] <= marginal[1] < 26573
        print("Size, true one-marginal, its product cost, minimizing probability and best product cost",
              n, float(mean[0]), tuple(map(float, marginal)), float(q[0]), tuple(map(float, optimum)),
              flush=True)
