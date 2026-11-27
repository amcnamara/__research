"""Exact chamber and matrix checks for the six-basis Mermin--Peres block cost."""

from collections import deque
from functools import reduce
from itertools import combinations
from math import gcd, sqrt

from contextual_plane_relaxation import square_contexts, trace


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def primitive(v, unoriented=True):
    common = reduce(gcd, v, 0)
    assert common
    if unoriented and next(x for x in v if x) < 0:
        common = -common
    return tuple(x // common for x in v)


def reflect(v, normal, unoriented=True):
    norm = dot(normal, normal)
    inner = 2 * dot(v, normal)
    return primitive(tuple(norm * x - inner * y for x, y in zip(v, normal)), unoriented)


def ray(matrix):
    start = next(i for i in range(4) if matrix[4 * i + i])
    return primitive(matrix[4 * start:4 * start + 4])


def cost_at(v, bases):
    result = [0] * 16
    for basis in bases:
        def score(m):
            return sum(m[4 * i + j] * v[i] * v[j] for i in range(4) for j in range(4))
        scores = [score(m) for m in basis]
        assert len(set(scores)) == 4
        first, second = sorted(range(4), key=scores.__getitem__)[:2]
        for i in range(16):
            result[i] += 3 * basis[first][i] + basis[second][i]
    return tuple(result)


def characteristic(m):
    powers = m
    traces = []
    for _ in range(4):
        traces.append(sum(powers[::5]))
        powers = tuple(sum(powers[4*i+k] * m[4*k+j] for k in range(4))
                       for i in range(4) for j in range(4))
    coeff = [1]
    for degree in range(1, 5):
        total = dot(traces, reversed(coeff))
        assert total % degree == 0
        coeff.append(-total // degree)
    return tuple(coeff)


def main():
    # Use 4 times the unit projectors throughout.
    bases = [[tuple(x // 2 for x in p) for p in family if trace(p)]
             for _, _, _, family in square_contexts()]
    assert all(sum(p[::5]) == 4 for basis in bases for p in basis)
    frames = set(frozenset(ray(p) for p in basis) for basis in bases)
    rays = set.union(*(set(frame) for frame in frames))
    assert len(rays) == 24 and len(frames) == 6
    tied = 0
    for frame in frames:
        for a, b in combinations(frame, 2):
            assert dot(a, a) == dot(b, b) and dot(a, b) == 0
            for sign in (1, -1):
                assert primitive(tuple(x + sign*y for x,y in zip(a,b))) in rays
                tied += 1
    for normal in rays:
        assert {frozenset(reflect(v, normal) for v in frame) for frame in frames} == frames

    def dual(v):
        x, y, z, w = v
        return primitive((x+y, x-y, z+w, z-w))
    assert {frozenset(dual(v) for v in frame) for frame in frames} == frames

    seed = (8,4,2,1)
    chamber_matrix = (2,-2,-1,0, -2,6,0,-1, -1,0,7,-1, 0,-1,-1,9)
    assert cost_at(seed,bases) == tuple(4*x for x in chamber_matrix)
    expected = (1,-24,196,-600,425)
    assert characteristic(chamber_matrix) == expected
    # Walk through the reflection orbit without quotienting by its central minus.
    queue, seen = deque([seed]), {seed}
    matrices = set()
    while queue:
        v=queue.popleft()
        matrices.add(cost_at(v,bases))
        for normal in rays:
            y=reflect(v,normal,unoriented=False)
            if y not in seen:
                queue.append(y)
                seen.add(y)
    assert len(seen)==1152
    scaled_polynomial = tuple(c*4**i for i,c in enumerate(expected))
    assert all(characteristic(m) == scaled_polynomial for m in matrices)
    beta = (12 - 3*sqrt(2) - sqrt((4+sqrt(2))**2+4))/2
    assert 0.9927782158 < beta < 0.9927782160
    eigen = (1, sqrt(2)-1, 4-2*sqrt(2)-beta, (4-2*sqrt(2)-beta)*(sqrt(2)-1))
    assert max(abs(dot(chamber_matrix[4*i:4*i+4],eigen)-beta*eigen[i])
               for i in range(4)) < 1e-13
    print(f'{len(rays)} reflecting lines, {tied} pair-sum or pair-difference normals, '
          f'{len(seen)} oriented regions, {len(matrices)} distinct cost matrices')
    print(f'Characteristic polynomial {expected}; minimum {beta:.12f}')


if __name__ == '__main__':
    main()
