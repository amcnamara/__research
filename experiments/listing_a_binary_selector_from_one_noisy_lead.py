"""List possible canonical selector polynomials from the low-bit lead row.

The input is row-major over the public (last point, hash). A None is erased.
The complete Q^2 list is polynomial in the written input but huge at full size.
"""
from fractions import Fraction as F
from itertools import product

from centered_rational_line_scores_for_a_public_pair import coefficients, priced
from check_the_soft_list_at_the_public_chain_threshold import factored_interpolation
from majority_on_uniform_reached_regular_syndromes import Evaluation
from near_uniform_protected_syndromes_by_affine_sampling import Field
from weak_literal_advice import Field as PolynomialField, interpolate, polynomial_roots


def messages(code, leads):
    q = code.q
    k = code.length
    if len(leads) != q*q or k < 2 or 64*k > q or any(b not in (0, 1, None) for b in leads):
        raise ValueError("incompatible scalar code")
    # Convert low(t · P(z)) to a Walsh query at the mask L(t ·).
    masks = [sum((code.mul[t][1 << j] & 1) << j for j in range(q.bit_length()-1)) for t in range(q)]
    assert sorted(masks) == list(range(q))
    values = [F(1, 2)]*(q*q)
    for i, b in enumerate(leads):
        if b is not None:
            values[i-i % q+masks[i % q]] = F(b)
    scores = coefficients(values, q)
    for j in range(q):
        # Center at one half, even for a constant or biased table.
        scores[j][0] = abs(F(1, 2)-sum(values[j*q:j*q+q])/q)
    rho = F(1, 16)
    assert sum(x*x for row in scores for x in row) <= q//4
    if sum(map(max, scores)) < q*rho:
        return ()
    rows, bound = priced(scores, k-1, rho)
    field = PolynomialField(q ^ code.mul[2][q//2])
    assert field.table == code.mul
    d, poly = factored_interpolation(rows, k, field)
    if d > bound:
        d, poly = interpolate(rows, k, field)
    assert d <= bound
    candidates = []
    for v in sorted(polynomial_roots(poly, k, field)):
        if max(v) > 1:
            continue
        ys = code.evaluate(v)
        cost = sum(1 if b is None else 2*int(b != (code.mul[i % q][ys[i//q]] & 1))
                   for i, b in enumerate(leads))
        if 8*cost <= 7*q*q:
            candidates.append(v)
    return tuple(candidates)


def test():
    # A scalar test of the post-isolation channel. No physical layout is assumed.
    q = 256
    code = Evaluation(q, Field(q).modulus, 4)

    def encode(v):
        return [code.mul[t][y] & 1 for y in code.evaluate(v) for t in range(q)]
    catalogue = {u: encode(u) for u in product((0, 1), repeat=4)}
    word = (1, 0, 1, 0)
    standard = catalogue[word]
    assert all(b == 0 for b in standard[q:2*q])
    table = standard.copy()
    for z in range(32, q):
        for t in range(q):
            # Balanced use of a bent function and its complement.
            table[q*z+t] ^= (((t >> 4) & t).bit_count() & 1) ^ int(z >= 144)
    assert sum(a != b for a, b in zip(standard, table)) == 7*q*q//16

    def compare(x):
        got = messages(code, x)
        expected = tuple(u for u, w in catalogue.items() if
                         8*sum(1 if b is None else 2*int(a != b) for a, b in zip(w, x)) <= 7*q*q)
        assert got == expected
        return got
    assert compare(table) == (word,)
    table[q] ^= 1
    assert compare(table) == ()
    blank = standard[:q*32]+[None]*(q*224)
    assert compare(blank) == (word,)
    print("16 messages, errors 28672 and 28673, erasures 57344")


if __name__ == "__main__":
    test()
