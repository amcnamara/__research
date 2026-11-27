"""Finite controls for the proper ternary reduction at the all-zero frame."""
from fractions import Fraction
from itertools import product


def loss(word, clauses):
    return sum(not any(word[abs(literal) - 1] == (literal > 0) for literal in clause)
               for clause in clauses)


def printed(clauses, k):
    s = 4
    result = []
    for index, (first, second, third) in enumerate(clauses, start=5):
        result.extend(((-s, first, index), (-index, second, third)))
    fresh = 5 + len(clauses)
    for i in range(k):
        a, b = fresh + 2 * i, fresh + 2 * i + 1
        result.extend((s, a * sa, b * sb) for sa, sb in product((-1, 1), repeat=2))
    assert all(len({abs(i) for i in clause}) == 3 for clause in result)
    return result, fresh + 2 * k - 1


def optimum(words, clauses):
    return min(loss(word, clauses) for word in product((0, 1), repeat=words))


def controls():
    triples = tuple(tuple(i * bit for i, bit in zip((1, 2, 3), signs))
                    for signs in product((-1, 1), repeat=3))
    cases = 0
    for clause in triples:
        gadget = printed([clause], 0)[0]
        for raw in product((0, 1), repeat=3):
            for selector in (0, 1):
                found = min(loss(raw + (selector, u), gadget) for u in (0, 1))
                assert found == selector * loss(raw, [clause])
                cases += 1
    for source in (triples, triples[1:], triples[:2], triples[-1:]):
        for k in (1, 2):
            clauses, width = printed(source, k)
            assert loss((0,) * width, clauses) == k
            assert optimum(width, clauses) == min(k, optimum(3, source))
    # Pythagorean points near theta=0 give exact event vectors g0,g1.
    for b in range(8, 32):
        tan_half = Fraction(1, b)
        cos = (1 - tan_half ** 2) / (1 + tan_half ** 2)
        sin = 2 * tan_half / (1 + tan_half ** 2)
        g0, g1 = (cos ** 2, cos * sin), (sin ** 2, -cos * sin)
        assert sum(a * c for a, c in zip(g0, g1)) == 0
        assert sum(a * a for a in g0) == cos ** 2 < 1
        assert (1 - g0[0]) ** 2 + g0[1] ** 2 == sin ** 2
        # A private unit-axis projection Pe has longitudinal coefficient z and
        # arbitrary transverse direction with squared length z-z².
        for z in (Fraction(i, 12) for i in range(13)):
            delta_squared = (z * (g0[0] - 1)) ** 2 + (z * g0[1]) ** 2
            delta_squared += (cos - 1) ** 2 * (z - z ** 2)
            assert delta_squared <= sin ** 2
    print("Split-clause minima:", cases)
    print("Exhaustive ternary formula images:", 8)
    print("Rational private displacements:", 24 * 13)


if __name__ == "__main__":
    controls()
