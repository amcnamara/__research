"""Exact signed measures and spectral certificates for the aggregate parity of strict Pauli lines."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product

from rounding_named_pauli_clause_measurements import lift_frame, lines, multiply, symplectic


def parity_sign(word):
    return (-1)**sum(a > b for i, a in enumerate(word) for b in word[i+1:])


def square_frames():
    square = ((4, 8, 12), (2, 1, 3), (6, 9, 15))
    contexts = []
    for column, number in product(range(2), range(3)):
        points = [None]*3
        letters = [None]*3
        for t in range(3):
            i, j = (t, number) if column else (number, t)
            role = (j-i) % 3
            points[role] = square[i][j]
            letters[role] = (i-role) % 3
        assert points[0] ^ points[1] == points[2]
        sign = (-1)**(multiply(*points[:2], 2)//2)
        contexts.append((points, letters, sign))
    assert {tuple(letters) for _, letters, _ in contexts} == set(permutations(range(3)))
    assert [h for _, _, h in contexts] == [1, 1, 1, 1, 1, -1]
    points = sum(map(list, square), [])
    mask = next(m for m in range(512) if all(
        h * (-1)**sum((m >> points.index(a)) & 1 for a in row) == parity_sign(letters)
        for row, letters, h in contexts))
    directions = range(1, 16)
    counts = Counter()
    frames = 0
    for x, z in product(directions, repeat=2):
        if not symplectic(x, z, 2):
            continue
        rest = [a for a in directions if not (symplectic(a, x, 2) or symplectic(a, z, 2))]
        for u, v in product(rest, repeat=2):
            if not symplectic(u, v, 2):
                continue
            images = {a: lift_frame(a, 2, ((x, u), (z, v))) for a in points}
            frames += 1
            for row, letters, _ in contexts:
                a, b, c = [images[p][0] for p in row]
                assert a ^ b == c and not symplectic(a, b, 2)
                phase = sum(images[p][1] + ((mask >> points.index(p)) & 1) for p in row)
                assert (-1)**(phase + multiply(a, b, 2)//2) == parity_sign(letters)
                counts[a, b, c] += 1
    target = {p for a, b, c, _ in lines(2) for p in permutations((a, b, c))}
    assert frames == 720 and set(counts) == target and set(counts.values()) == {48}
    return frames, sum(counts.values()), len(counts), mask


def glue(law, shared):
    """Resample the complements independently given the shared roles, then average out those roles."""
    groups = defaultdict(list)
    for word, (probability, signed) in law.items():
        fixed = tuple(a for i, a in enumerate(word) if i in shared)
        rest = tuple(a for i, a in enumerate(word) if i not in shared)
        groups[fixed].append((rest, probability, signed))
    mass = Counter()
    weight = Counter()
    for group in groups.values():
        total = sum(p for _, p, _ in group)
        for a, p, w in group:
            for b, q, z in group:
                mass[a+b] += p*q/total
                weight[a+b] += w*z/total
    assert sum(mass.values()) == 1
    assert all(abs(weight[a]) <= p for a, p in mass.items())
    return {a: (p, weight[a]) for a, p in mass.items()}


def team_components(law, left_roles):
    neighbors = defaultdict(set)
    edge = {}
    marginal = Counter()
    for word, (p, w) in law.items():
        left = (0, tuple(v for i, v in enumerate(word) if i in left_roles))
        right = (1, tuple(v for i, v in enumerate(word) if i not in left_roles))
        neighbors[left].add(right)
        neighbors[right].add(left)
        marginal[left] += p
        marginal[right] += p
        assert (left, right) not in edge
        edge[left, right] = w
    seen = set()
    for root in neighbors:
        if root in seen:
            continue
        reached = {root}
        frontier = [root]
        while frontier:
            for v in neighbors[frontier.pop()] - reached:
                reached.add(v)
                frontier.append(v)
        seen.update(reached)
        xs = sorted(v for v in reached if v[0] == 0)
        ys = sorted(v for v in reached if v[0] == 1)
        mass = sum(marginal[x] for x in xs)
        assert mass == sum(marginal[y] for y in ys)
        yield xs, ys, marginal, edge, mass


def positive_pivots(matrix):
    """Positive Schur pivots certify strict positive definiteness over the rationals."""
    pivots = []
    while matrix:
        p = matrix[0][0]
        assert p > 0
        pivots.append(p)
        matrix = [[matrix[i][j] - matrix[i][0]*matrix[0][j]/p for j in range(1, len(matrix))]
                  for i in range(1, len(matrix))]
    return pivots


def signed_contraction():
    law = {p: (F(1, 6), F(parity_sign(p), 6)) for p in permutations(range(3))}
    stages = []
    for roles in ({2}, {3}, {1, 4}):
        law = glue(law, roles)
        stages.append((len(law), sum(abs(w) for _, w in law.values())))
    before_split = law
    for roles in ({0, 2, 3}, set(range(10))):
        law = glue(law, roles)
        stages.append((len(law), sum(abs(w) for _, w in law.values())))
    assert stages == [(12, 1), (48, 1), (255, 1), (1959, F(17, 18)), (1, F(14, 15))]
    histogram = Counter()
    pivots = []
    bound = 0
    for xs, ys, marginal, edge, p in team_components(before_split, {1, 2, 4, 6}):
        histogram[len(xs), len(ys), p] += 1
        sigma = F(17, 20) if len(xs) == 12 else F(1)
        if sigma < 1:
            schur = [[(sigma**2*marginal[x] if x == z else 0)
                      - sum(edge.get((x, y), 0)*edge.get((z, y), 0)/marginal[y] for y in ys)
                      for z in xs] for x in xs]
            pivots.extend(positive_pivots(schur))
        bound += p*sigma
    assert histogram == {(1, 1, F(1, 288)): 12, (1, 1, F(1, 240)): 12,
                         (7, 7, F(11, 120)): 3, (12, 12, F(19, 90)): 3}
    assert bound == F(181, 200) and len(pivots) == 36
    return stages, bound, len(pivots)


if __name__ == "__main__":
    print("Symplectic frames, signed square atoms, strict questions and gauge", square_frames())
    print("Conditional signed laws, two-team bound and positive rational pivots", signed_contraction())
