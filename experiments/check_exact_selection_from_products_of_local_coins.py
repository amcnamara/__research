"""Rational absorbing systems, exhaustive backward maps, and actual product draws."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

from exact_selection_from_products_of_local_coins import ProductMenu, balanced_order, pilot_order


def absorb(ratios, *, time=False):
    """Solve the tridiagonal Dirichlet system on the actual interval by elimination."""
    n = len(ratios)
    upper, rhs = [], []
    for j in range(-n+1, n):
        right = ratios[j % n] / (1+ratios[j % n])
        left = 1-right
        value = F(1) if time else right * (j == n-1)
        pivot = F(1)
        if upper:
            pivot += left * upper[-1]
            value += left * rhs[-1]
        upper.append(-right/pivot)
        rhs.append(value/pivot)
    for i in reversed(range(len(rhs)-1)):
        rhs[i] -= upper[i]*rhs[i+1]
    return rhs[n-1]


def exact_walks():
    count = 0
    values = (F(1,3), F(2,3), F(1), F(3,2), F(3))
    for length in range(1, 6):
        for ratios in product(values, repeat=length):
            total = prod(ratios)
            assert absorb(ratios) == total/(1+total)
            order = balanced_order(ratios)
            assert sorted(order) == list(range(length))
            prefix = F(1)
            bound = (max(ratios)/min(ratios))**length
            for k, i in enumerate(order, 1):
                prefix *= ratios[i]
                assert 1/bound <= prefix**length / total**k <= bound
            count += 1
    for k in (4, 8, 16, 32, 64):
        trap = (F(1,3),)*k + (F(3),)*k
        balanced = tuple(trap[i] for i in balanced_order(trap))
        assert absorb(trap) == absorb(balanced) == F(1,2)
        assert absorb(trap, time=True) >= 3**(k-1)
        assert absorb(balanced, time=True) <= 16*(2*k)**2
    return count, absorb(trap, time=True), absorb(balanced, time=True)


def backward_maps():
    checked = 0
    for weights in ((1, 3), (1, 2, 9), (1, 1, 3, 125), (4, 4, 6, 2)):
        q = len(weights)
        pairs = list(combinations(range(q), 2))
        pi = [F(w, sum(weights)) for w in weights]
        average_steps = sum(F(comb(q,2), comb(k,2)) for k in range(2,q+1))
        assert average_steps == (q-1)**2
        for image in product(range(q), repeat=q):
            proposed = [F(0)]*q
            for a,b in pairs:
                for winner in (a,b):
                    mass = F(weights[winner], (weights[a]+weights[b])*len(pairs))
                    for i in range(q):
                        result = image[winner if i in (a,b) else i]
                        proposed[result] += mass*pi[i]
            assert proposed == [sum(pi[i] for i in range(q) if image[i] == j)
                                for j in range(q)]
            checked += 1
    return checked


def coin(p):
    return lambda rng: rng.randrange(p.denominator) < p.numerator


def draws():
    rng = Random(631)
    rows = ((F(1), F(1,2)), (F(1,2), F(1,4)), (F(3,4), F(1,3)))
    menu = ProductMenu([[coin(p) for p in row] for row in rows])
    weights = [prod(row) for row in rows]
    counts = [0]*len(rows)
    for _ in range(8000):
        counts[menu.draw(rng)] += 1
    for weight, count in zip(weights, counts):
        assert abs(F(count, sum(counts))-weight/sum(weights)) < F(1,45)
    assert ProductMenu([[]]).draw(rng) == 0
    alpha = [coin(F(1,4))]*4 + [coin(F(1))]*3
    beta = [coin(F(1))]*4 + [coin(F(1,4))]*3
    order = pilot_order(alpha, beta, rng)
    assert sorted(order) == list(range(7))
    ratios = [F(1,4)]*4 + [F(4)]*3
    assert absorb([ratios[i] for i in order]) == F(1,5)
    return counts


if __name__ == "__main__":
    print("exact intervals, grouped and balanced final hitting times", exact_walks())
    print("backward map equations", backward_maps())
    print("draws among three products", draws())
