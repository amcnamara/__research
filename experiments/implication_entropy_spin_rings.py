"""Finite tests of ideal entropy sectors, poset counters and physical reweighting."""

from fractions import Fraction
from itertools import combinations, product


def integer_counter(count):
    n = 0
    edges = []
    for bit in bin(count)[3:]:
        n += 1  # independent fresh bit doubles the count
        if bit == "1":
            edges.extend((n, i) for i in range(n))
            n += 1
    return n, edges


def models(n, edges):
    return [w for w in range(1 << n)
            if all(w >> i & 1 <= w >> j & 1 for i, j in edges)]


def test_posets():
    for k in range(1, 129):
        n, edges = integer_counter(k)
        assert len(models(n, edges)) == k
    gated = 0
    for p in range(1, 9):
        for q in range(1, 9):
            a, x = integer_counter(p)
            b, y = integer_counter(q)
            t = a + b
            edges = x + [(a+i, a+j) for i, j in y]
            edges += [(i, t) for i in range(a)] + [(t, a+j) for j in range(b)]
            rows = models(t+1, edges)
            assert sum((w >> t) == 1 for w in rows) == p
            assert sum((w >> t) == 0 for w in rows) == q
            gated += 1
    return gated


def test_entropy():
    trials = 0
    for n in range(2, 5):
        possible = list(combinations(range(n), 2))
        for choice in range(1 << len(possible)):
            edges = [e for i, e in enumerate(possible) if choice >> i & 1]
            sets = []
            for word in range(1 << n):
                e = sum((word >> i & 1) * (word >> j & 1) for i, j in edges)
                sets.append((word.bit_count(), e))
            alpha = max(size for size, failures in sets if not failures)
            assert all(size <= alpha + failures for size, failures in sets)
            for ell in (1, 2):
                r = 3
                lam = Fraction(1, 16)
                active = passive = 0
                for size, failures in sets:
                    satellites = 2**(ell*size) * (1+lam)**(ell*(n-size))
                    active += (1+lam)**r * satellites * lam**failures
                    passive += 2**r * satellites * lam**(failures+size)
                assert 2**r <= passive <= 2**r * (1+lam)**(ell*n) * (1+2**ell*lam)**n
                assert 2**(ell*alpha) <= active <= (1+lam)**(r+ell*n) * 2**(n+ell*alpha)
                trials += 1
    return trials


A = 341
W = 3*A+1


def weight(controls, spacers, pin=None):
    tables = []
    for c, k in zip(controls, spacers):
        tables.append((c, True))
        tables.extend([(1, False)] * k)
    mat = [[int(i == j) for j in range(3)] for i in range(3)]
    for h, (c, field) in enumerate(tables):
        cell = [[(1+int(field and s != 0)) * (A+int((s-c*t) % 3 == (h == len(tables)-1)))
                 * int(pin is None or h != pin[0] or s == pin[1])
                 for t in range(3)] for s in range(3)]
        mat = [[sum(mat[i][j]*cell[j][k] for j in range(3)) for k in range(3)]
               for i in range(3)]
    return sum(mat[i][i] for i in range(3))


def test_physical():
    implications = [(0, 1), (2, 3)]
    physical = {(c, d): weight((c, d), (1, 1)) for c, d in product(range(2), repeat=2)}
    assert list(physical.values()) == [3051813339136, 3053005803520,
                                       3053006151680, 3054199082550]
    det = physical[0, 0]*physical[1, 1] - physical[0, 1]*physical[1, 0]
    assert det == 1241721811763200
    truth = lambda w: tuple(int((w >> i & 1) <= (w >> j & 1)) for i, j in implications)
    for flips in range(16):
        table = [physical[truth(w ^ flips)] for w in range(16)]
        assert any(table[x & y]*table[x | y] < table[x]*table[y]
                   for x, y in combinations(range(16), 2))
    checked = 0
    for spacers in product((1, 2, 3), repeat=2):
        native_z = [weight(truth(w), spacers) for w in range(16)]
        native_pin = [weight(truth(w), spacers, (0, 0)) for w in range(16)]
        detached = [(15*A+5 if truth(w)[0] else 15*A+3) *
                    (15*A+5 if truth(w)[1] else 15*A+3) for w in range(16)]
        bridge_scale = Fraction(W**sum(spacers), 9)
        low = bridge_scale
        high = bridge_scale
        for k in spacers:
            low *= 1-Fraction(1, W**k)
            high *= 1+Fraction(2, W**k)
        accepted = []
        for w in range(16):
            ratio = Fraction(native_z[w], detached[w])
            assert low <= ratio <= high
            accepted.append(Fraction(detached[w], sum(detached)) * ratio/high)
            checked += 1
        assert [v/sum(accepted) for v in accepted] == [Fraction(z, sum(native_z)) for z in native_z]
        marginal = sum(pr/sum(accepted)*Fraction(nz, z)
                       for pr, nz, z in zip(accepted, native_pin, native_z))
        assert marginal == Fraction(sum(native_pin), sum(native_z))
    return checked


if __name__ == "__main__":
    gates = test_posets()
    print(f"128 integer counters, {gates} gated poset comparisons")
    print(f"{test_entropy()} independent-set entropy controls")
    print(f"{test_physical()} exact bridge ratios, 9 corrected full marginals, 16 excluded gauges")
