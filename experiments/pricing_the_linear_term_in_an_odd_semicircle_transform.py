"""Integer lower certificate for the two quantum XOR comparisons.

Use F(p(z)) where p=(89z-11z^3)/100. All nonleading powers cost
at most the appropriate relaxation value. The tail is priced by Parseval.
"""
from fractions import Fraction
from math import comb, lcm


def bound(n):
    # The table holds pi^2 [z^r] sum_{j<=n,odd} c_j^2 p(z)^j.
    assert n % 2 == 1
    D = 100**n * lcm(*range(1, n+3))**2
    coeff = [0]*(3*n+1)
    mass = 0
    for j in range(1, n+1, 2):
        # pi^2 c_j^2 = (4*(j+1)/(j*(j+2)))^2.
        u, rem = divmod(D*(4*(j+1))**2, (j*(j+2))**2 * 100**j)
        assert rem == 0
        total = 0
        for k in range(j+1):
            term = u*comb(j, k)*89**(j-k)*(-11)**k
            coeff[j+2*k] += term
            total += abs(term)
        assert total == u*100**j
        mass += total
    main = coeff[1]
    assert 900*main == 89*64*D
    rest = sum(abs(x) for x in coeff[2:])
    # The rest of the series costs at most 1 - mass/(pi^2 D).
    numerator = main-rest+mass
    assert numerator > 0
    lower = Fraction(numerator*49, 484*D)-1  # pi < 22/7
    print(n, "floor at 10^6", (lower*10**6).__floor__(),
          "scaled main, rest, total", *(s*10**6//D for s in (main, rest, mass)))
    return lower


if __name__ == "__main__":
    assert bound(63) > Fraction(31, 50)
    assert bound(399) > Fraction(63, 100)
