"""List possible binary selectors from a scalar prediction with arbitrary row signs.

Predictions concern a single selector. This module supplies the transfer
from a good predictor, leaving public construction of a predictor open.
"""

from fractions import Fraction as F
from math import ceil

from deterministic_tensor_lists_for_affine_prism_votes import scalar_interpolate
from majority_on_uniform_reached_regular_syndromes import Evaluation
from near_uniform_protected_syndromes_by_affine_sampling import Field
from weak_literal_advice import Field as PolynomialField
from weak_literal_advice import interpolate, polynomial_roots


def spectrum(bits):
    """Unnormalized Walsh coefficients of the predicted signs."""
    w = [1-2*b for b in bits]
    d = 1
    while d < len(w):
        for i in range(0, len(w), 2*d):
            for j in range(i, i+d):
                w[j], w[j+d] = w[j]+w[j+d], w[j]-w[j+d]
        d *= 2
    return w


def unsigned_list(code, row, rho=F(14, 100)):
    """Return all binary messages with mean absolute correlation at least rho."""
    q = code.q
    if len(row) != q*q or any(b not in (0, 1) for b in row):
        raise ValueError("one bit per scalar address")
    if not isinstance(rho, F) or not 0 < rho <= 1:
        raise ValueError("positive rational threshold through one")
    if q >= 64*code.length and rho >= F(14, 100):
        cap = 256
    elif q*rho*rho >= 16*code.length:
        cap = ceil(8/rho)
    else:
        raise ValueError("uncertified interpolation parameters")
    field = PolynomialField(q ^ code.mul[2][q//2])
    assert field.table == code.mul
    scores = [[abs(c) for c in spectrum(row[i:i+q])] for i in range(0, q*q, q)]
    assert all(sum(v*v for v in a) == q*q for a in scores)
    weight = max(1, code.length-1)
    scale = 1
    while True:
        ms = [{y: n for y, c in enumerate(r) if (n := scale*c//q - 1) > 0}
              for r in scores]
        cost = sum(n*(n+1)//2 for r in ms for n in r.values())
        upper = (scale*rho-2)*q
        if upper > 0:
            d = ceil(upper)-1
            h = d//weight
            if (h+1)*(d+1)-weight*h*(h+1)//2 > cost:
                break
        if scale == cap:
            raise AssertionError("degree bound failed")
        scale = min(2*scale, cap)
    degree, poly = interpolate(ms, weight+1, field)
    assert degree < upper
    return tuple(x for x in sorted(polynomial_roots(poly, code.length, field))
                 if max(x) <= 1
                 and sum(r[y] for r, y in zip(scores, code.evaluate(x))) >= rho*q*q)


def check():
    q = 256
    code = Evaluation(q, Field(q).modulus, 4)
    # The error word has 110 ones, correlation 36/256 at frequency
    # zero, and correlation at most 32/256 in magnitude elsewhere.
    drop = {108, 106, 229, 94, 84, 167, 232, 254, 239, 86}
    errors = {h for h in range(q) if ((h & 15) & (h >> 4)).bit_count() % 2} - drop
    assert len(errors) == 110
    scores = spectrum([int(h in errors) for h in range(q)])
    assert scores[0] == 36
    assert max(map(abs, scores[1:])) == 32
    for beta in (0, 1):
        v = (1-beta, beta, 0, 1)
        word = code.encoding(v)
        noisy = tuple(x ^ int(i % q in errors) for i, x in enumerate(word))
        flipped = tuple(x ^ ((i//q) & 1) for i, x in enumerate(noisy))
        assert sum(x != y for x, y in zip(word, flipped)) == q*q//2
        assert scalar_interpolate(code, noisy, F(43, 100)) == (word,)
        assert unsigned_list(code, flipped) == (v,)
        print("bit", beta, "unsigned list", v, "after half the rows were complemented")

    # Auxiliary fields may be much larger than the target field.
    # Check the worst-case dimension and score inequalities exactly.
    for exp in range(1, 25):
        rho = F(1, 2**exp)
        length = (1 << (2*exp)) - 1
        aux = 4
        while aux*rho*rho < 16*length:
            aux *= 4
        scale = ceil(8/rho)
        cost = aux*scale**2//2
        bound = int(aux*scale*rho/2)
        h = bound//(length-1)
        assert (h+1)*(bound+1)-(length-1)*h*(h+1)//2 > cost
        assert bound < (scale*rho-2)*aux
    print("auxiliary field budgets", 24)


if __name__ == "__main__":
    check()
