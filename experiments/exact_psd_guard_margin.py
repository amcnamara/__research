"""Exact coordinate, leverage, and square-certificate controls for the PSD margin."""

from fractions import Fraction
from itertools import combinations, product
from random import Random

import averaged_guard_metrics as m


def rank_mod(rows, prime=1009):
    pivots = {}
    for row in rows:
        a = [v % prime for v in row]
        for j in range(len(a)):
            if not a[j]:
                continue
            if j not in pivots:
                inv = pow(a[j], -1, prime)
                pivots[j] = [(x*inv) % prime for x in a]
                break
            factor = a[j]
            a = [(x-factor*y) % prime for x, y in zip(a, pivots[j])]
    return len(pivots)


def sign(x, S):
    return 1 - 2*((x & S).bit_count() % 2)


def frame_controls(excluded):
    pts, _ = m.compiled_group(excluded)
    F = {p: tuple(a for r in p for a in r) for p in pts}
    flag = {x: tuple(m.ONE if x == j else m.ZERO for j in range(8)) for x in range(8)}
    directions = []
    for S in range(8):
        basis = tuple(sum(sign(x, S)*F[flag[x]][j] for x in range(8))
                      for j in range(56))
        assert basis == tuple(4*sign(x, S)*int(q == 0) for x in range(8) for q in range(7))
        directions.append(basis)
    for c in excluded:
        for e, (v, _) in enumerate(m.EDGES):
            j = m.SCOPES[v].index(e)
            selected = sum(1 << i for i, a in enumerate(m.ATOMS[v]) if a[j])
            port = tuple(m.frame(v, selected) if x == c else m.ZERO for x in range(8))
            signed = tuple(a-2*b for a, b in zip(F[flag[c]], F[port]))
            assert signed == tuple(4*int(x == c and q == e+1) for x in range(8) for q in range(7))
            directions.append(signed)
    assert all(m.dot(x, y) == 0 for x, y in combinations(directions, 2))
    assert [m.dot(v, v) for v in directions] == [128]*8+[16]*(6*len(excluded))
    rank = rank_mod(F.values())
    assert rank == len(directions) == 8+6*len(excluded)
    return rank, pts


def square_controls(pts, allowed):
    rng = Random(65032)
    tests = 0
    for x in allowed:
        for _ in range(40):
            sample = [(rng.choice(pts), rng.randint(-8,8)) for _ in range(9)]
            # z times the frame in every raw word (native coordinates scaled by four).
            total = [[sum(t*p[y][j] for p, t in sample) for j in range(7)] for y in range(8)]
            energy = Fraction(sum(m.dot(row, row) for row in total), 8*16)
            raw_value = sum(t*int(p[x] == m.ONE) for p,t in sample)
            assert all(p[x] in (m.ONE, m.ZERO) for p, _ in sample)
            coeff = [Fraction(sum(sign(y, S)*total[y][0] for y in range(8)), 32)
                     for S in range(8)]
            non_scalar = Fraction(sum(sum(row[j]**2 for j in range(1,7)) for row in total), 128)
            squares = sum((sign(x, S)*coeff[T]-sign(x, T)*coeff[S])**2
                          for S,T in combinations(range(8), 2))
            assert 8*energy - raw_value**2 == squares+8*non_scalar >= 0
            tests += 1
    return tests


def scope_controls():
    # Patterns sharing a locus can be incompatible, independent, or positively correlated.
    guards = [((0,1,2), 0), ((0,1,2), 1), ((0,1,3), 0), ((3,4,5), 0)]
    def g(raw, c):
        scope, bad = guards[c]
        return int(sum(((raw >> v) & 1) << j for j,v in enumerate(scope)) == bad)
    Q = [[Fraction(sum(g(x,i)*g(x,j) for x in range(64)),64)
          for j in range(4)] for i in range(4)]
    assert Q[0] == [Fraction(1,8), 0, Fraction(1,16), Fraction(1,64)]
    checks = 0
    for c, d, e, f in product(range(4),range(4),range(6),range(6)):
        actual = sum(g(x,c)*g(x,d)*int(e == f) for x in range(64))
        assert Fraction(actual,64) == Q[c][d]*int(e == f)
        checks += 1
    # Feasible assignments of one four-atom private sum have a signed port of
    # squared value exactly equal to the false guard. This includes every star.
    for v, a in enumerate(m.ATOMS):
        for flag in product(range(2), repeat=4):
            active = sum(flag)
            if active > 1:
                continue
            for j in range(3):
                port = sum(f*w[j] for f,w in zip(flag,a))
                assert (active-2*port)**2 == active
                checks += 1
    return checks


if __name__ == '__main__':
    ranks, squares = [], 0
    for exclusions in ([7], list(range(1,8)), list(range(8))):
        rank, pts = frame_controls(exclusions)
        ranks.append(rank)
        squares += square_controls(pts, set(range(8))-set(exclusions))
    print('Exact orthogonal directions and ranks on three guard tables:', ranks)
    print('Scalar and nonscalar square identities at satisfying assignments:', squares)
    print('Joint forbidden-pattern frame and local signed-port checks:', scope_controls())
