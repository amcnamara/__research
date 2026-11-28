"""Check the two translated shear actions on composite grids and their cut budgets."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt
from random import Random

from check_prime_side_cold_switch import directions, inside_edges


def order(q, point, layer):
    x, y = point
    return 2*q//gcd(2*q, 2*x+layer, 2*y+layer)


def move(vector, index):
    x, y = vector
    return ((x+2*y, y), (x-2*y, y), (x, y+2*x), (x, y-2*x))[index]


def integrate_grids(rng):
    inventory = Counter()
    for q in (97, 120, 128, 181, 192, 225, 240, 256, 315, 384):
        cutoff = isqrt(isqrt(q))
        low = {}
        for point in product(range(q), repeat=2):
            types = [j for j in (0, 1) if order(q, point, j) <= cutoff]
            if types:
                assert len(types) == 1
                low[point] = types[0]
        nearby = {point for a in low for j in (0, 1) for point in directions(q, *a, j)}
        for point in nearby | low.keys():
            contacts = []
            for j in (0, 1):
                w = tuple(2*x+j for x in point)
                for index, neighbor in enumerate(directions(q, *point, j)):
                    transformed = tuple(x % (2*q) for x in move(w, index))
                    assert transformed == tuple((2*x+j) % (2*q) for x in neighbor)
                    assert order(q, point, j) == order(q, neighbor, j)
                    inventory['literal moves'] += 1
                    if neighbor in low:
                        contacts.append((j, low[neighbor]))
            if point in low:
                assert all(j == kind == low[point] for j, kind in contacts)
            else:
                assert len(contacts) <= 1
            inventory['checked contact lists'] += 1
        for root in low:
            for j, k in product((0, 1), repeat=2):
                for a in directions(q, *root, j):
                    for b in directions(q, *a, k):
                        assert b not in low or low[b] == low[root]
                        inventory['two-step paths from low sites'] += 1
        for _ in range(72):
            root = rng.choice(tuple(low)) if rng.randrange(2) else (rng.randrange(q), rng.randrange(q))
            used, boundary = {root}, {a for j in (0, 1) for a in directions(q, *root, j)}-{root}
            for size in range(1, 26):
                if size in (1, 2, 3, 5, 8, 13, 21, 25):
                    edges = sum(inside_edges(q, used, j) for j in (0, 1))
                    assert 20*edges <= 51*size
                    inventory['actual small-set counts'] += 1
                chosen = rng.choice(sorted(boundary))
                used.add(chosen)
                boundary.update(v for j in (0, 1) for v in directions(q, *chosen, j))
                boundary -= used
        inventory['grid labels'] += q*q
        inventory['low sites'] += len(low)
    return dict(inventory)


def affine_constants():
    h = (1, 1)
    assert len({move(h, i) for i in range(4)}) == 4
    assert all(move(move(h, i), j) != h for i, j in product(range(4), repeat=2) if i ^ 1 != j)
    vectors = 0
    # Compute the exact translation using w_j(z)=0 over the rationals, at z=-j*h/2.
    for start, finish in product((0, 1), repeat=2):
        for layers in ((), *((j,) for j in (0, 1)), *product((0, 1), repeat=2)):
            for signs in product(range(4), repeat=len(layers)):
                w = (0, 0)
                current = start
                for layer, index in zip(layers, signs):
                    w = tuple(x+layer-current for x in w)
                    w = move(w, index)
                    current = layer
                b = tuple(x+finish-current for x in w)
                assert all(abs(x) <= 18 and x % 2 == (finish-start) % 2 for x in b)
                if len(layers) in (1, 2) and all(j == 1-start for j in layers) and finish == start:
                    if len(signs) == 1 or signs[0] ^ 1 != signs[1]:
                        assert b != (0, 0)
                vectors += 1
    kappa, a = F(1, 32), F(51, 20)
    ratio = 2+(1+2*kappa)*(1+kappa)/(2+kappa)
    assert ratio == F(2641, 1040) < a
    price = (8-3*a)/(8-a)
    assert price == F(7, 109) > F(1, 16)
    allocations = 0
    for total in range(1, 257):
        for f in range(total+1):
            p = total-f
            assert p-f+max(0, (8-2*a)*f-a*p) >= total*price
            assert min(2*total+(1+2*kappa)*p, (3+kappa)*total-(1-kappa)*p) <= ratio*total
            allocations += 1
    return vectors, allocations


def high_order_composite_balls():
    q = 2**254
    radius = 0
    while (3**(8*(radius+1)+4)+1)**4 < q:
        radius += 1
    sizes = []
    for j in (0, 1):
        for point in ((1, 0), (3, 1), (2**220, 3), (0, 4431903)):
            assert order(q, point, j)**4 > q
            visited, boundary = {point}, {point}
            for _ in range(radius):
                reached = {neighbor for x, y in boundary for neighbor in directions(q, x, y, j)}
                boundary = reached-visited
                visited.update(boundary)
            excess = inside_edges(q, visited, j)-len(visited)+1
            assert excess in (0, 1)
            sizes.append(len(visited))
    return radius, sum(sizes)


if __name__ == '__main__':
    print('Actual even, odd, prime, and prime-power grids:', integrate_grids(Random(95423)), flush=True)
    print('Integral short translations and joint bag inequalities:', affine_constants(), flush=True)
    print('High-order composite ball radius and visited labels:', high_order_composite_balls(), flush=True)
