"""Exact controls for tilted clauses, global ternary fillings, and row-space wells."""

from collections import Counter, defaultdict
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations
from math import comb
from random import Random


def sign(a, b):
    return (-1) ** ((a & b).bit_count() % 2)


def packet_identities():
    entries = fiber_cases = 0
    for t in (Fraction(1, 5), Fraction(2, 3), Fraction(1)):
        for charge in (0, 1):
            forbidden = [f for f in range(8) if f.bit_count() % 2 != charge]
            for x in range(8):
                for y in range(8):
                    raw = sum(sign(f, x ^ y) for f in forbidden) * t**(6-x.bit_count()-y.bit_count())
                    predicted = 0
                    if x == y:
                        predicted = 4*t**(6-2*x.bit_count())
                    elif x ^ y == 7:
                        predicted = (-1)**(charge+1) * 4*t**3
                    assert raw == predicted
                    entries += 1
    for mask in range(256):
        fiber = [v for v in range(8) if mask & (1 << v)]
        # Common factor at exterior pattern R is t^(2|R|+6)/(1+t²)^3.
        projected = sum(sum(sign(f, v) for v in fiber)**2 for f in (1, 2, 4, 7))
        directed_boundary = sum((v ^ 7) not in fiber for v in fiber)
        assert projected == 4*directed_boundary
        fiber_cases += 1
    return entries, fiber_cases


def as_mask(sites):
    return sum(1 << i for i in sites)


def binary_rank(rows):
    pivots = {}
    for x in rows:
        while x:
            p = x.bit_length() - 1
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
    return len(pivots)


def torus_paths():
    filled = height = length = 0
    for side in (5, 7, 8, 10, 11):
        def horizontal(x, y):
            return as_mask(y * side + (x+j) % side for j in range(3))

        def vertical(x, y):
            return as_mask(((y+j) % side)*side + x for j in range(3))

        rows = [fn(x, y) for x in range(side) for y in range(side) for fn in (horizontal, vertical)]
        assert binary_rank(rows) == side**2
        for y in range(side):
            for x in range(side):
                moves = [horizontal(x, y)]
                cursor = (x+1) % side
                while cursor != (x+2) % side:
                    moves.extend([horizontal(cursor, y), horizontal(cursor+1, y)])
                    cursor = (cursor+3) % side
                partial = 0
                for row in moves:
                    partial ^= row
                    height = max(height, partial.bit_count())
                assert partial == 1 << (y*side+x)
                assert len(moves) <= 2*side+1
                length = max(length, len(moves))
                filled += 1
        # For every seam choice and color, all uncut horizontal/vertical rows pass.
        for sx in range(side):
            for sy in range(side):
                color = as_mask(y*side+x for x in range(side) for y in range(side)
                                if ((x-sx) % side + (y-sy) % side) % 3)
                for x in range(side):
                    for y in range(side):
                        if (x-sx) % side < side-2:
                            assert sign(color, horizontal(x, y)) == 1
                        if (y-sy) % side < side-2:
                            assert sign(color, vertical(x, y)) == 1
    assert height <= 6
    return filled, height, length


def finite_row_balls():
    rng = Random(24143)
    n = 21
    for _ in range(200):
        rows = []
        for _ in range(4):
            sites = list(range(n))
            rng.shuffle(sites)
            rows.extend(as_mask(sites[i:i+3]) for i in range(0, n, 3))
        if binary_rank(rows) != n:
            continue
        ball = {0}
        for _ in range(3):
            ball.update([s ^ row for s in ball for row in rows])
        if all(s.bit_count() != 1 for s in ball):
            break
    else:
        raise AssertionError("expected a full-rank ball with no singleton")
    assert 0 not in {1 ^ s for s in ball}
    weights = Counter(s.bit_count() for s in ball)
    edges_by_exponent = Counter()
    direct_by_exponent = Counter()
    boundary = []
    for row in rows:
        fibers = defaultdict(list)
        indices = [j for j in range(n) if row & (1 << j)]
        for s in ball:
            exterior = s & ~row
            local = sum(((s >> j) & 1) << i for i, j in enumerate(indices))
            fibers[exterior].append(local)
            if s ^ row not in ball:
                exponent = 2*s.bit_count() + 6 - 2*(s & row).bit_count()
                edges_by_exponent[exponent] += 4
                boundary.append(s.bit_count())
        for exterior, parts in fibers.items():
            energy = sum(sum(sign(f, v) for v in parts)**2 for f in (1, 2, 4, 7))
            direct_by_exponent[2*exterior.bit_count()+6] += energy
    assert edges_by_exponent == direct_by_exponent
    assert weights[0] == 1 and weights[1] == 0 and boundary
    t = Fraction(1, 80)
    norm = sum(count*t**(2*j) for j, count in weights.items())
    singleton_mass = n*t*t / (1+t*t)**n
    assert singleton_mass > 100*(norm-1)
    return n, len(rows), len(ball), len(boundary)


def rank_probability():
    n = 9
    rows = [(0, 1, 2), (3, 4, 5), (6, 7, 8)]
    for k in range(n+1):
        even = sum(all(not (as_mask(subset) & as_mask(row)).bit_count() % 2 for row in rows)
                   for subset in combinations(range(n), k))
        predicted = comb(n//3, k//2)*3**(k//2) if k % 2 == 0 and k//2 <= n//3 else 0
        assert even == predicted
    return n+1


def heights_from(start, n, rows):
    best = [n+1] * (1 << n)
    best[start] = 0
    heap = [(0, start)]
    while heap:
        height, state = heappop(heap)
        if height != best[state]:
            continue
        for row in rows:
            neighbor = state ^ row
            value = max(height, (state | neighbor).bit_count())
            if value < best[neighbor]:
                best[neighbor] = value
                heappush(heap, (value, neighbor))
    return best


def positive_principal_minor(matrix, deleted):
    keep = [i for i in range(len(matrix)) if i not in deleted]
    minor = [[matrix[i][j] for j in keep] for i in keep]
    # Proper principal minors of an irreducible Markov Laplacian are positive.
    denominator = 1
    for k in range(len(minor)-1):
        pivot = minor[k][k]
        assert pivot > 0
        for i in range(k+1, len(minor)):
            for j in range(k+1, len(minor)):
                value = pivot * minor[i][j] - minor[i][k] * minor[k][j]
                quotient, remainder = divmod(value, denominator)
                assert not remainder
                minor[i][j] = quotient
        denominator = pivot
    return minor[-1][-1]


def exponent_controls():
    rng = Random(7453)
    systems = 0
    for n in (4, 5, 6):
        candidates = [as_mask(triple) for triple in combinations(range(n), 3)]
        for _ in range(8):
            rows = rng.sample(candidates, rng.randrange(n, len(candidates)+1))
            if binary_rank(rows) < n:
                continue
            root_heights = heights_from(0, n, rows)
            singleton_height = max(root_heights[1 << i] for i in range(n))
            worst_drop = 0
            for state in range(1, 1 << n):
                heights = heights_from(state, n, rows)
                first_lower = min(height for x, height in enumerate(heights)
                                  if x.bit_count() < state.bit_count())
                worst_drop = max(worst_drop, first_lower - state.bit_count())
            assert worst_drop == singleton_height-1
            systems += 1
    # Independent characteristic-polynomial low-temperature exponent on four sites.
    # q=t². Directed-forest coefficients are bounded by 5^16 (root or one of
    # four outgoing rows), so a base above that bound separates all coefficients.
    n = 4
    rows = [as_mask(t) for t in combinations(range(n), 3)]
    size, base = 1 << n, 1 << 40
    assert (len(rows)+1)**size < base
    matrix = [[0]*size for _ in range(size)]
    for s in range(size):
        for row in rows:
            rate = base**(3-(s & row).bit_count())
            matrix[s][s] += rate
            matrix[s][s ^ row] -= rate
    degrees = []
    for removed in (1, 2):
        coefficient = sum(positive_principal_minor(matrix, deleted)
                          for deleted in combinations(range(size), removed))
        degree = 0
        while not coefficient % base:
            coefficient //= base
            degree += 1
        degrees.append(degree)
    # The ratio of these elementary symmetric eigenvalue polynomials is the
    # reciprocal trace of the inverse on the positive spectrum, comparable to the gap.
    root = heights_from(0, n, rows)
    exponent_in_t = 2*(degrees[0]-degrees[1])
    assert exponent_in_t == 2*(max(root[1 << i] for i in range(n))-1)
    return systems, exponent_in_t


if __name__ == "__main__":
    entries, subsets = packet_identities()
    filled, height, length = torus_paths()
    n, rows, sets, boundary = finite_row_balls()
    layers = rank_probability()
    systems, exponent = exponent_controls()
    print(f"Verified {entries} signed packet entries and all {subsets} restricted fibers.")
    print(f"Verified {filled} torus singleton paths, maximum observed weight {height} and length {length}.")
    print(f"Verified all {layers} marked weights on a triple partition.")
    print(f"Verified raw-clause energy against {boundary} boundary moves on a {sets}-state well "
          f"of {rows} full-rank checks on {n} variables.")
    print(f"Verified optimal barrier heights on {systems} systems; exact Laplacian minors "
          f"give small-tilt exponent {exponent} on four sites.")
