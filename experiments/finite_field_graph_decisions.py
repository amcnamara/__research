"""Check graph-factor extraction from comparison circuits in prime characteristic."""
from math import comb
from itertools import product
from random import Random


class Jets:
    """Dense univariate power series over F_p, truncated at the supplied length."""
    def __init__(self, prime, length):
        self.p = prime
        self.n = length

    def constant(self, value):
        return [value % self.p] + [0]*(self.n-1)

    def add(self, a, b, scale=1):
        return [(x+scale*y) % self.p for x, y in zip(a, b)]

    def mul(self, a, b):
        out = [0]*self.n
        for i, x in enumerate(a):
            if x:
                for j in range(self.n-i):
                    out[i+j] += x*b[j]
        return [v % self.p for v in out]

    def horner(self, coefficients, y):
        result = self.constant(0)
        for c in reversed(coefficients):
            result = self.add(self.mul(result, y), c)
        return result

    def divide_in_fraction_field(self, numerator, denominator):
        j = next(i for i, x in enumerate(denominator) if x)
        assert not any(numerator[:j])
        inverse = pow(denominator[j], -1, self.p)
        out = [0]*self.n
        for i in range(self.n-j):
            cross = sum(out[k]*denominator[j+i-k] for k in range(i))
            out[i] = (numerator[j+i]-cross)*inverse % self.p
        return out


def graph_test_coefficients(jets, target, multiplicity):
    # Expand (Y-F)^e (1+Y-F) as a polynomial in Y before computing any derivative.
    ans = [jets.constant(1)]
    for step in range(multiplicity+1):
        c = jets.add(jets.constant(step == multiplicity), target, -1)
        ans = [jets.mul(c, ans[0])] + [
            jets.add(a, jets.mul(c, b)) for a,b in zip(ans, ans[1:])
        ] + [ans[-1]]
    return ans


def hasse(jets, coefficients, order):
    return [jets.add(jets.constant(0), c, comb(i, order))
            for i,c in enumerate(coefficients) if i >= order]


def root_tests():
    rng = Random(40566)
    allowed = inseparable = checks = 0
    for p in (2, 3, 5, 7, 11):
        jets = Jets(p, 38)
        for d in range(2, 6):
            for e in range(1, 6):
                target = jets.constant(0)
                target[:d+1] = [rng.randrange(p) for _ in range(d)] + [rng.randrange(1, p)]
                r = graph_test_coefficients(jets, target, e)
                ry = hasse(jets, r, 1)
                simple = hasse(jets, r, e-1)
                simple_y = hasse(jets, simple, 1)
                assert jets.horner(r, target) == jets.constant(0)
                slope = jets.horner(simple_y, target)
                assert slope == jets.constant(e)
                if e % p == 0:
                    inseparable += 1
                    continue
                y = jets.constant(target[0])
                y[1] = (target[1]+1) % p
                y_exact = jets.constant(target[0])
                degree = 1
                while degree <= d:
                    top = jets.horner(r, y)
                    bottom = jets.horner(ry, y)
                    correction = jets.divide_in_fraction_field(top, bottom)
                    y = jets.add(y, correction, -e)
                    y_exact = jets.add(y_exact, jets.divide_in_fraction_field(
                        jets.horner(simple, y_exact), jets.horner(simple_y, y_exact)), -1)
                    degree *= 2
                    assert y[:degree] == target[:degree] == y_exact[:degree]
                    # Preserve the proven jet and keep the next actual denominator nonzero.
                    y[degree] = (target[degree]+1) % p
                    checks += 1
                allowed += 1
    return allowed, inseparable, checks


def graph_paths():
    # Each witness has a distinct exceptional vertical line. The alternate expression
    # deliberately has a larger multiplicity along the target graph.
    examined = 0
    p = 193
    for x in range(p):
        f = (x*x*x+x+2) % p
        for y in range(p):
            special = 0
            for bit in range(4):
                val = y-f
                if x == bit:
                    r = val**4
                    special += 1
                else:
                    r = (x-bit)*val**3
                assert (r % p == 0) == (y == f)
            assert special == int(x < 4)
            examined += 1
    return examined


def trace_coordinates():
    irreducibles = {2: 0b111, 3: 0b1011, 4: 0b10011,
                    5: 0b100101, 6: 0b1000011, 7: 0b10000011, 8: 0x11B}
    evaluated = 0
    for bits, modulus in irreducibles.items():
        size = 1 << bits

        def square(x):
            value = sum(1 << (2*j) for j in range(bits) if x >> j & 1)
            while value >= size:
                value ^= modulus << (value.bit_length()-bits-1)
            return value

        fibers = [0, 0]
        for x in range(size):
            y = x
            trace = 0
            for _ in range(bits):
                trace ^= y
                y = square(y)
            assert y == x and trace in (0, 1)
            fibers[trace] += 1
            evaluated += 1
        assert fibers == [size//2]*2
    return evaluated


def predictor_and_grid_tests():
    p = 257
    list_tests = 0
    for witnesses in (1, 2, 4):
        for outputs in (1, 2, 3):
            for error_size in (1, 3, 5):
                # Target x; every register 2x-jL differs formally even after a shift.
                # The k*2^r lists cover disjoint translates of the L-element error set.
                hits = sum(any((2*x-j*error_size-x) % p < error_size
                               for j in range(witnesses*outputs)) for x in range(p))
                assert hits == witnesses*outputs*error_size
                list_tests += 1
    rng = Random(409881)
    grids = 0
    for _ in range(20):
        tables = [[[rng.randrange(-5, 6) for _ in range(2)] for _ in range(2)]
                  for _ in range(4)]
        claimed = rng.randrange(-8, 9)
        original = extended = 0
        # A 2x2 square has a four-edge cyclic ordering; random tables are signed.
        for edge_word in product(range(3), repeat=4):
            weight = 1
            for v in range(4):
                left, right = edge_word[v-1], edge_word[v]
                if left < 2 and right < 2:
                    weight *= tables[v][left][right]
                elif left == right == 2:
                    weight *= -claimed if v == 0 else 1
                else:
                    weight = 0
            extended += weight
        for i,j,k,l in product(range(2), repeat=4):
            original += tables[0][l][i]*tables[1][i][j]*tables[2][j][k]*tables[3][k][l]
        assert extended == original-claimed
        grids += 1
    return list_tests, grids


if __name__ == '__main__':
    print('unit multiplicities, inseparable multiplicities, checked paired Newton steps', root_tests())
    print('integer-coordinate finite-field graph paths', graph_paths())
    print('trace and Frobenius point evaluations', trace_coordinates())
    print('sharp scalar list-prediction cases and signed grid subtractions', predictor_and_grid_tests())
