"""Exact controls for free scaffold signs and linearization of guarded right edges."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt
from random import Random

from projecting_native_parity_errors import affine, reducer, xor_columns


def bit(x,i):
    return (x >> i) & 1


def parity(x):
    return x.bit_count() % 2


def cuts(n,edges):
    return {sum((bit(x,u)^bit(x,v)) << j for j,(u,v) in enumerate(edges))
            for x in range(1 << n)}


def positive_definite(matrix):
    a = [row[:] for row in matrix]
    for i in range(len(a)):
        if a[i][i] <= 0:
            return False
        for j in range(i+1,len(a)):
            factor = a[j][i]/a[i][i]
            for k in range(i+1,len(a)):
                a[j][k] -= factor*a[i][k]
    return True


def scaffold():
    # 2-by-2 Margulis scaffold: each vertex has four positive holds and two
    # ports to each coordinate neighbor. Each forward nonloop has its own sign.
    edges = [(u,u^v) for u in range(4) for v in (1,2)]
    words = cuts(4,edges)
    assert len(words) == 8
    hist = Counter()
    for s in range(256):
        dist = min((s^w).bit_count() for w in words)
        hist[dist] += 1
        mat = [[F(1,2) if i == j else F(0) for j in range(4)] for i in range(4)]
        for j,(u,v) in enumerate(edges):
            delta = F((-1)**bit(s,j),8)
            mat[u][v] -= delta
            mat[v][u] -= delta
        if dist:
            # Unsigned gap is 1/2. Test half the scalar-rounding lower bound.
            for i in range(4):
                mat[i][i] -= F(dist,320)
            assert positive_definite(mat)
        else:
            assert not positive_definite(mat)
    assert hist[0] == 8
    # Larger exact coset-ball counts with radius one, beyond the split cuts.
    many = [edge for edge in combinations(range(4),2) for _ in range(3)]
    cutlist = cuts(4,many)
    covered = {w^f for w in cutlist for f in [0]+[1 << j for j in range(18)]}
    assert len(covered) <= len(cutlist)*sum(comb(18,j) for j in (0,1))
    assert len(covered) == 152
    return sum(hist.values()),len(covered)


def triangle():
    checks = 0
    for right_signs in product(range(4),repeat=3):
        sigma = [parity(v) for v in right_signs]
        if sum(sigma)%2 != 1:
            continue
        for guards in product(range(2),repeat=3):
            raw,active = [],[]
            for x in range(8):
                rloss = aloss = 0
                for i in range(3):
                    t = bit(x,i)^bit(right_signs[i],0)
                    u = bit(x,(i+1)%3)^bit(right_signs[i],1)
                    aloss += guards[i]*(t^u)
                    rloss += guards[i]+t+u == 2
                raw.append(rloss)
                active.append(aloss)
                checks += 1
            assert min(raw) == min(active) == int(all(guards))
    return checks


def solve_equations(eqs,n):
    """List of (mask, constant) equations mask*x = constant."""
    cols = [sum(bit(mask,i) << j for j,(mask,_) in enumerate(eqs)) for i in range(n)]
    rhs = sum(c << j for j,(_,c) in enumerate(eqs))
    return affine(cols,rhs)


def right_parity_test(edges,n,cap):
    groups = defaultdict(lambda: ([],[]))
    for u,v,color,b,s in edges:
        groups[color][b].append(((1 << u)^(1 << v),s))
    pairs = [tuple(pair) for sides in groups.values() for pair in product(*sides)]
    def branch(basis):
        _,reduce = reducer(basis)
        for (a,_),(b,_) in pairs:
            if all(reduce(t)[0] for t in (a,b,a^b)):
                if len(basis) == cap:
                    return None
                for t in (a,b,a^b):
                    found = branch(basis+[t])
                    if found is not None:
                        return found
                return None
        return basis
    basis = branch([])
    if basis is None:
        return None,None
    for assigned in product(range(2),repeat=len(basis)):
        start, free = solve_equations(list(zip(basis,assigned)),n)
        eqs = []
        for (a,s),(b,t) in pairs:
            def value(x):
                return (parity(a&x)^s)*(parity(b&x)^t)
            c = value(start)
            linear = sum((value(start^v)^c) << k for k,v in enumerate(free))
            for z in range(1 << len(free)):
                assert value(start^xor_columns(free,z)) == (c^parity(z&linear))
            eqs.append((linear,c))
        sol = solve_equations(eqs,len(free))
        if sol is not None:
            right = start^xor_columns(free,sol[0])
            left = {}
            for col,sides in groups.items():
                left[col] = next(b for b in (0,1)
                                 if all(parity(a&right) == s for a,s in sides[b]))
            assert all(left[col] != b or bit(right,u)^bit(right,v) == s
                       for u,v,col,b,s in edges)
            return basis,right
    return basis,None


def eliminate():
    rng = Random(162)
    systems = tested = passes = 0
    for _ in range(90):
        n,q = 6,4
        edges = [(*rng.sample(range(n),2),rng.randrange(q),rng.randrange(2),rng.randrange(2))
                 for _ in range(rng.randrange(7,18))]
        brute = any(all(bit(x,u)^bit(x,v) == s for u,v,col,b,s in edges if bit(a,col) == b)
                    for x in range(1 << n) for a in range(1 << q))
        for cap in range(n):
            basis,right = right_parity_test(edges,n,cap)
            tested += 1
            if basis is not None:
                assert (right is not None) == brute
                passes += brute
                break
        else:
            raise AssertionError('edge parities have dimension at most n-1')
        systems += 1

    # Many independent quadratic constraints, sharing only the tested right parity.
    r = 10
    edges = [(u,2+i,i,u,i%2) for i in range(r) for u in (0,1)]
    basis,right = right_parity_test(edges,2+r,1)
    assert basis is not None and len(basis) == 1 and right is not None
    return systems,tested,passes


def cactus(cycles):
    # Each listed negative cycle is compatible and records its required active guards.
    owners = {}

    def match(cycle_id, seen):
        for color in cycles[cycle_id]:
            if color in seen:
                continue
            seen.add(color)
            if color not in owners or match(owners[color], seen):
                owners[color] = cycle_id
                return True
        return False

    for index in range(len(cycles)):
        match(index, set())

    colors = sorted({color for cycle in cycles for color in cycle})

    def expected(word):
        total = F(0)
        for cycle in cycles:
            if all(word[color] == value for color, value in cycle.items() if color in word):
                total += F(1, 2 ** sum(color not in word for color in cycle))
        return total

    matched = {color: 1 - cycles[index][color] for color, index in owners.items()}
    matched.update({color: 0 for color in colors if color not in matched})
    assert expected(matched) <= len(cycles) - len(owners)

    mean = expected({})
    # All test cycles have at least two guards and at least three edges.
    assert mean <= F(len(cycles), 4)
    direct = [sum(all(bits[colors.index(c)] == v for c, v in cycle.items())
                  for cycle in cycles) for bits in product(range(2), repeat=len(colors))]
    assert mean == F(sum(direct), len(direct))
    word = {}
    for color in colors:
        zero = expected({**word, color: 0})
        one = expected({**word, color: 1})
        assert (zero + one) / 2 == expected(word)
        word[color] = int(one < zero)
    assert min(direct) <= expected(word) <= mean
    return min(direct), expected(word), len(cycles) - len(owners)


def cactus_controls():
    # Three common guards realize all eight possible active triangles. Every
    # setting leaves one negative cycle, while at most three cycles can be matched.
    all_triangles = [dict(enumerate(bits)) for bits in product(range(2), repeat=3)]
    assert cactus(all_triangles) == (1, 1, 5)
    rng = Random(194)
    for _ in range(50):
        cycles = [{color: rng.randrange(2) for color in rng.sample(range(7), rng.randrange(2, 6))}
                  for _ in range(rng.randrange(4, 14))]
        cactus(cycles)
    return 51


def planted_triangles():
    total = 0
    for k in range(1, 6):
        roots = [(5*i + 3) % 8 for i in range(k)]
        forbidden = [set(range(8)) - {root} for root in roots]
        hist = Counter(sum(word[i] == row for i, rows in enumerate(forbidden) for row in rows)
                       for word in product(range(8), repeat=k))
        assert hist == {j: comb(k, j) * 7**j for j in range(k+1)}
        total += sum(hist.values())
    for k in range(32, 512):
        padded = (1 + isqrt(21*k - 1))**2
        assert 6*padded <= 7*21*k
        assert 32*F(4*k, 5) > padded
    return total


if __name__ == '__main__':
    print('Margulis sign settings and radius-one scaffold settings:',*scaffold())
    print('Native guarded triangle word checks:',triangle())
    print('Branching comparisons, dimension caps tried, split instances:',*eliminate())
    print('Cactus matching and conditional-expectation systems:', cactus_controls())
    print('Fair left words on planted triangle systems:', planted_triangles())
