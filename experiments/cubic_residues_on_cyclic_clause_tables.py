"""Explicit cyclic NO tables and planted YES tables with the same signed cubic coefficients."""

from collections import Counter
from fractions import Fraction
from itertools import product


def cubic_corner(p, i, j):
    label = 8*pow((i+2*j) % p, 3, p)//p
    return tuple(1 if label >> k & 1 else -1 for k in range(3))


def deterministic_no(p):
    return tuple(cubic_corner(p, i, j) for i, j in product(range(p), repeat=2))


def sign_product(corner):
    return corner[0]*corner[1]*corner[2]


def matched_plant(corners, word):
    """Assign the same corner inventory in each parity bucket by integer transportation."""
    d = len(word[0])
    targets = tuple((word[0][i], word[1][j], word[2][(i+j) % d])
                    for i, j in product(range(d), repeat=2))
    output = list(corners)
    labels = tuple(product((-1, 1), repeat=3))
    for parity in (-1, 1):
        stocks = Counter(c for c in corners if sign_product(c) == parity)
        sites = {v: [] for v in labels}
        for i, (corner, target) in enumerate(zip(corners, targets, strict=True)):
            if sign_product(corner) == parity:
                sites[target].append(i)
        # The left vertices are the at most four stocked corners. The right
        # vertices are the eight possible planted values; each has a capacity.
        usage = Counter()
        filled = Counter()
        for start, supply in stocks.items():
            while supply:
                first = (0, start)
                parent, queue = {first: None}, [first]
                free = None
                for kind, value in queue:
                    if kind == 1 and filled[value] < len(sites[value]):
                        free = (kind, value)
                        break
                    neighbors = ([(1, w) for w in labels if w != value] if kind == 0
                                 else [(0, v) for v in stocks if usage[v, value]])
                    for v in neighbors:
                        if v not in parent:
                            parent[v] = (kind, value)
                            queue.append(v)
                if free is None:
                    raise ValueError("the planted word is incompatible with the corner counts")
                amount = min(supply, len(sites[free[1]])-filled[free[1]])
                path = []
                v = free
                while parent[v] is not None:
                    u = parent[v]
                    if u[0] == 0:
                        path.append((u[1], v[1], 1))
                    else:
                        path.append((v[1], u[1], -1))
                        amount = min(amount, usage[v[1], u[1]])
                    v = u
                for u, v, direction in path:
                    usage[u, v] += direction*amount
                filled[free[1]] += amount
                supply -= amount
        for (corner, target), amount in usage.items():
            for _ in range(amount):
                output[sites[target].pop()] = corner
    return tuple(output)


def dyadic_residue_bounds(log_floor):
    """Rational upper bounds using 2^log_floor <= p < 2^(log_floor+1)."""
    m = log_floor
    l1 = 16*(m+2)
    single = Fraction(8, 1<<m) + Fraction(2*l1, 1<<(m//4))
    # sqrt(1/p + (8/p)^2 + 2*L^2*p^-1/4) <= 1/sqrt(p)+8/p+2*L*p^-1/8.
    triple = Fraction(1, 1<<(m//2)) + Fraction(8, 1<<m) + Fraction(2*l1, 1<<(m//8))
    return single, triple


def explicit_prime():
    k = 207
    p = k*(1<<256)+1
    if not k < 1<<256 or pow(5, (p-1)//2, p) != p-1:
        raise ArithmeticError("failed the two-power order certificate")
    return p
