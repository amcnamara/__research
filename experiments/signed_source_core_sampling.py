"""Exact isolated-sector comparisons for heavy equality cores and private nonlinear clauses."""

from fractions import Fraction
from itertools import product
from math import prod
from random import Random


LAM = Fraction(1, 1 << 24)
R = 3
EDGES = ((0, 1), (1, 2), (0, 2))
POTENTIAL = (0, 1, 0)


def gate_factor(b, literals):
    a, u, v = literals
    return sum(LAM**(int(s != (b and not a)) + int(s and not u and not v))
               for s in range(2))


def clauses(core, satellites, no):
    for e, (i, j) in enumerate(EDGES):
        left, right = core[i] ^ POTENTIAL[i], core[j] ^ POTENTIAL[j]
        for _ in range(R):
            yield (1-left, right, right)
            yield (left, 1-right, 1-right)
        yield (left, right, satellites[e])
        if no:
            yield (satellites[e],)*3
            yield (1-satellites[e],)*3


def isolated(b, x, z, no):
    pin = (sum(x)+sum(z)) if not b else 0
    return LAM**pin * prod(gate_factor(b, c) for c in clauses(x, z, no))


def run():
    scope = 4*R+2
    # The triangle has expansion at least one and each core bit has two residual clauses.
    bounds = (LAM*(1+LAM)**scope, 2**scope * LAM**(R-2))
    assert max(bounds) < 1
    comparisons = gates = 0
    counts = []
    for b in (0, 1):
        for lit in product(range(2), repeat=3):
            g = gate_factor(b, lit)
            if b:
                base = LAM**int(not any(lit))
                assert base <= g <= 2*base
            else:
                assert 1+LAM**2 <= g <= 1+LAM
            gates += 1
    for no in (False, True):
        models = sum(all(any(c) for c in clauses(x, z, no))
                     for x in product(range(2), repeat=3)
                     for z in product(range(2), repeat=3))
        counts.append(models)
        for b, ref in ((0, (0, 0, 0)), (1, POTENTIAL), (1, tuple(1-v for v in POTENTIAL))):
            for x in product(range(2), repeat=3):
                d = sum(u != v for u, v in zip(x, ref))
                if b and d > 1:
                    continue
                left = right = Fraction(0)
                for z in product(range(2), repeat=3):
                    a = isolated(b, x, z, no)
                    refval = isolated(b, ref, z, no)
                    assert a <= bounds[b]**d * refval
                    left += a
                    right += refval
                    comparisons += 1
                assert left <= bounds[b]**d * right
                comparisons += 1
    assert counts == [9, 0]
    return gates, comparisons, counts


def extremal_checks():
    # All non-modular terms have nonpositive coefficients; the generated
    # cubic functions are submodular, with arbitrary mixed reference words.
    rng = Random(8163)
    checks = 0
    for _ in range(40):
        terms = {mask: (-rng.randrange(4) if mask.bit_count() >= 2 else rng.randrange(-5, 6))
                 for mask in range(1, 32) if mask.bit_count() <= 3}
        v = [sum(coef for mask, coef in terms.items() if u & mask == mask) for u in range(32)]
        for c in range(8):
            full = min(Fraction(v[x + 8*z]-v[c + 8*z], (x ^ c).bit_count())
                       for x in range(8) if x != c for z in range(4))
            extremes = []
            for x in range(8):
                if x == c:
                    continue
                if (x & c) == c:
                    extremes.append(Fraction(v[x+24]-v[c+24], (x ^ c).bit_count()))
                if (x & c) == x:
                    extremes.append(Fraction(v[x]-v[c], (x ^ c).bit_count()))
            assert full == min(extremes)
            checks += 1
    for x in product(range(2), repeat=3):
        for z in product(range(2), repeat=3):
            drop = sum((1-x[i]*x[j])*(1+z[e]) for e, (i, j) in enumerate(EDGES))
            assert drop >= 3-sum(x)
            checks += 1
    return checks


if __name__ == '__main__':
    gates, comparisons, counts = run()
    boundary = extremal_checks()
    print(f"{gates} exact soft gate factors, {comparisons} signed-core source defect ratios; "
          f"YES/NO nonlinear source ground counts {counts}; {boundary} submodular margin tests.")
