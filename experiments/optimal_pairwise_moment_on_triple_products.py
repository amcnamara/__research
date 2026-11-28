"""Exact checks of the pairwise reverse-moment optimum for products of binary triples."""

from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod


SIGN = tuple((-1)**x.bit_count() for x in range(8))


def feature_masks(n):
    singles = [1 << i for i in range(n)]
    return singles + [i | j for i, j in combinations(singles, 2)]


def parity_product(values, sign):
    return prod(value for value, parity in zip(values, SIGN) if parity == sign)


def sqrt_bounds(number, precision=64):
    """Directed rational bounds, using integer square root on a dyadic grid."""
    scaled = number.numerator << (2*precision)
    root = isqrt(scaled // number.denominator)
    denominator = 1 << precision
    low = F(root, denominator)
    high = low if root*root*number.denominator == scaled else F(root+1, denominator)
    assert low*low <= number <= high*high
    return low, high


def scalar_sign(squares, v):
    """Sign of the parity log equation at a rational v in the unnormalized target scale."""
    bounds = [sqrt_bounds(p2+v*v) for p2 in squares]
    lo = [a+s*v for (a, _), s in zip(bounds, SIGN)]
    hi = [b+s*v for (_, b), s in zip(bounds, SIGN)]
    assert min(lo) > 0
    if parity_product(lo, 1) > parity_product(hi, -1):
        return 1
    if parity_product(hi, 1) < parity_product(lo, -1):
        return -1
    raise AssertionError("insufficient precision to separate the two parity products")


def known_optimum(odds, shift):
    """q is pairwise, escort=q−c·parity. The unnormalized target squares are q·escort."""
    features = feature_masks(3)
    raw = [prod(f for mask, f in zip(features, odds) if x & mask == mask) for x in range(8)]
    q = tuple(F(a, sum(raw)) for a in raw)
    assert parity_product(q, 1) == parity_product(q, -1)
    c = shift*min(q)
    escort = tuple(a-c*s for a, s in zip(q, SIGN))
    squares = tuple(a*b for a, b in zip(q, escort))
    assert min(escort) > 0 and sum(escort) == 1
    v = c/2
    radicals = [(a+b)/2 for a, b in zip(q, escort)]
    assert all(r*r == p2+v*v for r, p2 in zip(radicals, squares))
    assert tuple((r+s*v)/sum(radicals) for r, s in zip(radicals, SIGN)) == q
    assert tuple((r-s*v)/sum(radicals) for r, s in zip(radicals, SIGN)) == escort
    assert tuple(p2/a for p2, a in zip(squares, q)) == escort
    assert sum(squares[i]/q[i] for i in range(8)) == 1
    for step in (min(q)/3, min(q)/1024):
        assert scalar_sign(squares, v-step) == -1
        assert scalar_sign(squares, v+step) == 1
    # For normalized p, C*=1/(sum sqrt(q·escort))²; equality at c=0.
    if c:
        assert sum(sqrt_bounds(p2)[1] for p2 in squares) < 1
        assert parity_product(squares, 1) != parity_product(squares, -1)
    else:
        assert squares == tuple(a*a for a in q)
    return q, escort, squares


def check_product(blocks):
    n = 3*len(blocks)
    features = feature_masks(n)
    atoms = []
    for x in range(1 << n):
        triple_words = [(x >> (3*j)) & 7 for j in range(len(blocks))]
        q, escort, target2 = (prod(block[i][word] for block, word in zip(blocks, triple_words))
                              for i in range(3))
        assert target2 == q*escort
        atoms.append((q, escort, target2))
    assert sum(row[0] for row in atoms) == sum(row[1] for row in atoms) == 1
    for mask in features:
        indices = [x for x in range(len(atoms)) if x & mask == mask]
        assert sum(atoms[x][0] for x in indices) == sum(atoms[x][1] for x in indices)

    # Coordinate tilts include every cross-block pair. The final profiles tilt all
    # unary and pair features simultaneously, with both attractive and repulsive odds.
    profiles = [[(mask, odds)] for mask in features for odds in (F(3, 2), F(2, 3))]
    dense_odds = (F(2), F(3, 2), F(2, 3), F(1, 2), F(7, 5))
    for offset in range(3):
        profiles.append([(mask, dense_odds[(j+offset) % len(dense_odds)])
                         for j, mask in enumerate(features)])
    for profile in profiles:
        tilt = [prod(f for mask, f in profile if x & mask == mask) for x in range(len(atoms))]
        norm = sum(q*t for (q, _, _), t in zip(atoms, tilt))
        q_new = [q*t/norm for (q, _, _), t in zip(atoms, tilt)]
        assert sum(q_new) == 1
        # Unnormalized target squares divide out precisely the product of the optimal moments.
        ratio = sum(p2/a for (_, _, p2), a in zip(atoms, q_new))
        assert ratio == norm*sum(e/t for (_, e, _), t in zip(atoms, tilt))
        assert ratio > 1
    return len(atoms), len(features), len(profiles)


def main():
    fixtures = (
        ((1, 1, 1, 1, 1, 1), F(24, 25)),
        ((2, F(1, 3), 3, F(2, 3), 4, F(3, 5)), F(-3, 4)),
        ((F(2, 5), 2, F(4, 3), 3, F(1, 2), 2), F(31, 32)),
        ((F(3, 2), F(4, 7), 1, F(2, 3), 2, F(1, 3)), F(0)),
        ((1, 3, F(1, 4), 2, F(1, 3), F(2, 3)), F(-63, 64)),
    )
    known = [known_optimum(odds, shift) for odds, shift in fixtures]
    # A fully rational normalized target gives an independent scale check.
    q, escort, squares = known[0]
    p = tuple(F(1 if s == 1 else 7, 32) for s in SIGN)
    scale = F(4, 5)
    u = F(3, 40)
    moment = sum(b*b/a for b, a in zip(p, q))
    assert sum(p) == 1 and moment == 1/scale**2 == F(25, 16)
    assert squares == tuple((scale*b)**2 for b in p)
    assert escort == tuple(b*b/(moment*a) for b, a in zip(p, q))
    roots = [(a+b)/(2*scale) for a, b in zip(q, escort)]
    assert all(r*r == b*b+u*u for r, b in zip(roots, p))
    assert q == tuple((r+s*u)/sum(roots) for r, s in zip(roots, SIGN))
    products = ((0,), (4,), (0, 1), (1, 3), (1, 2, 4))
    totals = [check_product([known[i] for i in setting]) for setting in products]
    atoms, gradients, directions = map(sum, zip(*totals))
    print(f"{len(known)} reconstructed triple optima, normalization and reversed escorts; "
          f"{4*len(known)} certified scalar-equation signs.")
    print(f"{len(products)} products, {atoms} joint atoms, {gradients} singleton/pair gradient entries "
          f"and {directions} strictly increasing pairwise perturbations.")


if __name__ == "__main__":
    main()
