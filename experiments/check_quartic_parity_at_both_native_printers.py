"""Exact polynomial certificates of the parity penalty at every temperature."""

from collections import Counter
from math import prod

from sympy import Poly, ZZ, symbols

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native


def native_polynomials(t, decorated):
    """Sum the actual rows at one anchor, dropping the free factor of two."""
    row = (1, 2, 3)
    anchor, last, blocks = print_native((row,), decorated)
    masks = literal_masks(blocks[0])
    tables = []
    for j in range(4):
        word = (1 << j) - 1
        histogram = Counter(loss(masks, word | (private << anchor))
                            for private in range(1 << (last - anchor)))
        assert all(count % 2 == 0 for count in histogram.values())
        tables.append(Poly.from_dict({(n,): count // 2 for n, count in histogram.items()},
                                     t, domain=ZZ))
    return tables


def positive_coefficients(poly):
    coeff = poly.all_coeffs()
    assert min(coeff) > 0
    return len(coeff), int(min(coeff))


def check():
    t, p, q, c = symbols("t p q c")
    minor = (1-c*p**2*q)**3*(1-c*q**3) - (1-c*p**3)*(1-c*p*q**2)**3
    assert Poly(minor - c*(p-q)**3*(1-c**2*p**3*q**3), p, q, c).is_zero
    scale = Poly((1-t)**4, t, domain=ZZ)
    fractions = []
    for decorated in (False, True):
        h0, h1, h2, h3 = native_polynomials(t, decorated)
        even, odd = h0*h2**3, h1**3*h3
        quartic = (odd - even).exquo(scale)
        wronskian = quartic*odd.diff() - quartic.diff()*odd
        assert quartic.eval(0) == odd.eval(0) > 0
        assert 16*quartic.eval(1) == odd.eval(1) > 0
        assert all(x >= 0 for x in odd.all_coeffs())
        assert positive_coefficients(quartic) == ((25, 1048576) if decorated else (21, 4096))
        counts = positive_coefficients(wronskian)
        assert counts == ((52, 4398046511104) if decorated else (44, 198180864))
        assert 128*wronskian.eval(1) == 13*odd.eval(1)**2
        fractions.append((quartic, odd))
        print("Decorated, degrees of quartic quotient and derivative certificate,"
              " minimum derivative-certificate coefficient:",
              decorated, quartic.degree(), wronskian.degree(), counts[1])
    (qb, ob), (qd, od) = fractions
    cross = (qd*ob - qb*od).exquo(Poly(t*(1-t)**2, t, domain=ZZ))
    count, least = positive_coefficients(cross)
    assert prod(o.eval(0) for _, o in fractions) > 0
    print("Strict decorated comparison, quotient coefficient count and minimum:", count, least)


if __name__ == "__main__":
    check()
