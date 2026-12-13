"""Find binary selector polynomials from one centered point-membership fiber."""

from math import isqrt

from charging_missed_public_chains_to_incident_points import CORRELATION
from majority_on_uniform_reached_regular_syndromes import Evaluation
from near_uniform_protected_syndromes_by_affine_sampling import Field
from recovering_a_selector_from_a_public_scalar_prediction import spectrum
from weak_literal_advice import Field as PolynomialField
from weak_literal_advice import interpolate, polynomial_roots


def exceeds(score, square):
    """Compare an integer with (63/500) sqrt(square)."""
    return score >= 0 and (500*score)**2 >= 63**2*square


def monomials(d, weight):
    if d < 0:
        return 0
    h = d//weight
    return (h+1)*(d+1)-weight*h*(h+1)//2


def multiplicities(scores, variance, length):
    q = len(scores)
    n = q*q
    # An optional fast check. If at most d top hits cannot pay the
    # threshold, one interpolation condition per top symbol can suffice.
    top = max(map(max, scores))
    other = max(c for row in scores for c in row if c < top)
    count = sum(row.count(top) for row in scores)
    for d in range(q):
        if monomials(d, length-1) > count:
            if not exceeds(d*top+(q-d)*other, n*n*variance):
                return [{y: 1 for y, c in enumerate(row) if c == top}
                        for row in scores], d
            break
    # The general score bound. At the last scale the monomial count
    # is sufficient for every valid field order and nonconstant fiber.
    scale = 1
    while scale <= 4096*q:
        d = isqrt(((scale*63)**2*variance-1)//(500*q)**2)-2*q
        if d >= 0:
            rows = [{y: r for y, c in enumerate(row) if (r := scale*c//(q*n)-1) > 0}
                    for row in scores]
            cost = sum(r*(r+1)//2 for row in rows for r in row.values())
            if monomials(d, length-1) > cost:
                return rows, d
        scale *= 2
    raise AssertionError("interpolation degree bound failed")


def centered_list(code, bits):
    """List all v with mean (p - bits) times (-1)^E(v) >= .126 sqrt(p(1-p))."""
    q = code.q
    n = q*q
    if code.length < 2 or q < 64*code.length:
        raise ValueError("need a scalar code with 2 <= length <= q/64")
    if len(bits) != n or any(b not in (0, 1) for b in bits):
        raise ValueError("one binary indicator per scalar address")
    mass = sum(bits)
    if mass in (0, n):
        return ()
    variance = mass*(n-mass)
    scores = []
    for i in range(0, n, q):
        signs = spectrum(bits[i:i+q])
        scores.append([(mass*q if y == 0 else 0)
                       - n*((q if y == 0 else 0)-v)//2 for y, v in enumerate(signs)])
    assert sum(c*c for row in scores for c in row) == q*n*variance
    rows, upper = multiplicities(scores, variance, code.length)
    field = PolynomialField(q ^ code.mul[2][q//2])
    assert field.table == code.mul
    d, polynomial = interpolate(rows, code.length, field)
    assert d <= upper
    return tuple(v for v in sorted(polynomial_roots(polynomial, code.length, field))
                 if max(v) <= 1 and exceeds(sum(r[y] for r, y in zip(scores, code.evaluate(v))),
                                            n*n*variance))


def check():
    q = 256
    code = Evaluation(q, Field(q).modulus, 2)
    assert 500*CORRELATION == 63
    for label in ((1, 0), (0, 1)):
        bits = []
        for a, value in enumerate(code.evaluate(label)):
            # Seven independent masks on the active halfspace at each nonroot.
            y = value or 1
            p = y & -y
            basis = [1 << i for i in range(8) if 1 << i != p]
            basis.pop(a % 7)
            chosen = {p} | {v ^ (0 if v & y else p) for v in basis}
            assert len(chosen) == 7
            bits.extend(int(h in chosen) for h in range(q))
        assert sum(bits) == 7*q
        scores = {}
        for mask in range(4):
            v = (mask & 1, mask >> 1)
            word = code.encoding(v)
            scores[v] = sum((7*q-q*q*z)*(1-2*b) for z, b in zip(bits, word))
        expected = tuple(sorted(v for v, s in scores.items()
                                if exceeds(s, q**4*(7*q)*(q*q-7*q))))
        got = centered_list(code, bits)
        assert got == expected and label in got
        raw_errors = sum(x != y for x, y in zip(bits, code.encoding(label)))
        assert 100*raw_errors > 43*q*q
        print("selector, raw errors, centered list", label, raw_errors, got)
    assert centered_list(code, [0]*(q*q)) == ()
    for e in range(8, 35, 2):
        q = 1 << e
        n = q*q
        scale = 4096*q
        for mass in (1, n//127, n//2, n-1):
            v = mass*(n-mass)
            d = isqrt(((scale*63)**2*v-1)//(500*q)**2)-2*q
            assert (8*d*q)**2 > scale**2*v
            assert monomials(d, max(q//64-1, 1))*2*n*n > scale**2*q*v


if __name__ == "__main__":
    check()
