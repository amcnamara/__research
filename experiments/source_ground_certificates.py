"""Integer controls for hidden-gauge contractions preserving optimal NAE loss."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def laplacian(n, conductances):
    result = [[0]*n for _ in range(n)]
    for (i, j), weight in conductances.items():
        result[i][i] += weight
        result[j][j] += weight
        result[i][j] -= weight
        result[j][i] -= weight
    return result


def is_psd(matrix):
    """Rational Schur complements, including zero pivots."""
    a = [list(map(Fraction, row)) for row in matrix]
    for i, row in enumerate(a):
        pivot = row[i]
        if pivot < 0:
            return False
        nz = [j for j in range(i+1, len(a)) if row[j]]
        if not pivot:
            if nz:
                return False
            continue
        for pos, j in enumerate(nz):
            ratio = row[j] / pivot
            for k in nz[pos:]:
                a[j][k] -= ratio * row[k]
    return True


def check_cut_rounding():
    rng = Random(47)
    certificates = comparisons = 0
    for n in range(2, 7):
        for _ in range(24):
            internal = {(i, j): rng.randrange(-3, 7) for i, j in combinations(range(n), 2)}
            b = [rng.randrange(6) for _ in range(n)]
            exterior = [rng.choice((-w, w)) for w in b]
            B = sum(b)
            lmat = laplacian(n, internal)
            need = [[2*(int(i == j)*b[i] - Fraction(b[i]*b[j], B or 1)) - lmat[i][j]
                     for j in range(n)] for i in range(n)]
            # Choose a checkable PSD margin, then attempt reducing its diagonal.
            d = [max(0, need[i][i] + sum(abs(row[j]) for j in range(n) if j != i))
                 for i, row in enumerate(need)]
            for i in range(n):
                candidate = d.copy()
                candidate[i] = Fraction(d[i], 2)
                if is_psd([[int(j == k)*candidate[j]-need[j][k]
                            for k in range(n)] for j in range(n)]):
                    d = candidate
            assert is_psd([[int(j == k)*d[j]-need[j][k] for k in range(n)]
                           for j in range(n)])
            for bits in product((0, 1), repeat=n):
                cut = sum(c for (i, j), c in internal.items() if bits[i] != bits[j])
                load = sum(w for w, bit in zip(b, bits) if bit)
                assert 4*(min(load, B-load)-cut) <= sum(d)
                outside = lambda spin: sum(abs(f) for f, bit in zip(exterior, spin)
                                           if bit != (f < 0))
                raw_rise = min(outside((0,)*n), outside((1,)*n)) - outside(bits) - cut
                assert 4*raw_rise <= sum(d)
                comparisons += 1
            certificates += 1
    return certificates, comparisons


def loss(word, clauses):
    total = 0
    for sites, signs, weight in clauses:
        vals = [((word >> i) & 1) ^ ((signs >> j) & 1) for j, i in enumerate(sites)]
        if vals[0] == vals[1] == vals[2]:
            total += weight
    return total


def pair_coefficients(clauses):
    coefficients = Counter()
    for sites, signs, multiplicity in clauses:
        for i, j in combinations(range(3), 2):
            pair = tuple(sorted((sites[i], sites[j])))
            equal = 1 ^ ((signs >> i) & 1) ^ ((signs >> j) & 1)
            coefficients[pair] += (2*equal - 1) * multiplicity
    return coefficients


def check_sharp():
    clauses = []
    for k, (i, j, disagree) in enumerate(((0, 2, 0), (1, 3, 0), (2, 3, 1))):
        for flip in (0, 1):
            clauses.append(((i, j, 4+k), (1^disagree)*2+4*flip, 1))
    scores = [loss(w, clauses) for w in range(128)]
    assert min(scores) == 0 and min(scores[w] for w in range(128) if w%4 in (0, 3)) == 1
    assert is_psd([[2, 2], [2, 2]])   # Diag(4,4) minus twice K


def block_clauses():
    clauses = []
    unsigned = Counter()
    for i in range(8):
        for j in range(8):
            z = 16 + 8*i + j
            scope = (i, 8+j, z)
            for pair in combinations(scope, 2):
                unsigned[pair] += 1
            if (i, j) != (0, 0):
                clauses.extend([(scope, 1, 1), (scope, 2, 1)])
            clauses.append((scope, 4, 3))
    return clauses, unsigned


def check_full_block():
    clauses, unsigned = block_clauses()
    weights = pair_coefficients(clauses)
    signed = {e: -a for e, a in weights.items()}
    assert sum(w for _, _, w in clauses) == 318 and len(weights) == 192
    assert sorted(weights.values()).count(3) == 1
    comparison = {e: 48*signed[e]-unsigned[e] for e in unsigned}
    diff = laplacian(80, comparison)
    assert all(sum(row) == 0 for row in diff) and is_psd([row[:-1] for row in diff[:-1]])
    lmat = laplacian(80, signed)
    gap_check = [[1600*lmat[i][j] - (80*int(i == j)-1) for j in range(79)]
                 for i in range(79)]
    assert is_psd(gap_check)  # 20 L minus the projection perpendicular to constants.

    assert sum(weights[p] > 0 for p in ((0, 8), (0, 16), (8, 16))) == 1
    assert {abs(weights[p]) for p in ((0, 8), (0, 16), (8, 16))} == {3}
    # Exact two-terminal resistance control by Kirchhoff's equations.
    potential = [15]+[7]*7+[0]+[8]*7
    current = [sum(potential[i]-potential[j] for j in (range(8, 16) if i<8 else range(8)))
               for i in range(16)]
    assert current == [64]+[0]*7+[-64]+[0]*7
    assert loss(0, clauses) == loss((1 << 80)-1, clauses) == 0
    return len(weights)


def small_lift(old, n, seed):
    rng = Random(seed)
    W = 32
    public = list(range(3*n))
    rng.shuffle(public)
    gauge = rng.getrandbits(3*n)
    clauses = []
    for g in range(n):
        scope = public[3*g:3*g+3]
        clauses.extend((scope, signs, w*W) for signs, w in ((1, 1), (2, 1), (4, 3)))
    for sites, signs, mult in old:
        clauses.append((tuple(public[3*i+rng.randrange(3)] for i in sites), signs, mult))
    switched = [(s, f ^ sum((gauge >> i & 1) << j for j, i in enumerate(s)), w)
                for s, f, w in clauses]
    coef = pair_coefficients(switched)
    # Recover the input groups from weights. For these three-site controls
    # enumerate the internal minimizer, then check its SDP rank certificate.
    remaining = set(public)
    groups, signs = [], {}
    while remaining:
        root = min(remaining)
        group = [root]
        remaining.remove(root)
        for i in group:
            for j in list(remaining):
                if abs(coef[tuple(sorted((i, j)))]) >= W:
                    remaining.remove(j)
                    group.append(j)
        assert len(group) == 3
        terms = [(i, j, coef[tuple(sorted((u, v)))]) for (i, u), (j, v)
                 in combinations(enumerate(group), 2)]
        def energy(t):
            return sum(c*t[i]*t[j] for i, j, c in terms)
        t = min(product((1, -1), repeat=3), key=energy)
        conductance = {(i, j): -c*t[i]*t[j] for i, j, c in terms}
        lmat = laplacian(3, conductance)
        assert is_psd([[lmat[i][j]-Fraction(3*int(i==j)-1, 3)
                        for j in range(3)] for i in range(3)])
        groups.append(group)
        signs.update(zip(group, t))
    q_scores = []
    for orientations in product((1,-1), repeat=n):
        word = sum((orientations[k]*signs[i] < 0) << i
                   for k, group in enumerate(groups) for i in group)
        q_scores.append(loss(word, switched))
    minimum = min(loss(word, old) for word in range(1 << n))
    assert min(q_scores) == minimum == min(loss(word, switched) for word in range(1 << (3*n)))
    return minimum, 1 << (3*n)


if __name__ == "__main__":
    print("Signed cut certificates and cut comparisons:", *check_cut_rounding())
    check_sharp()
    print("Sharp raw-loss increase:", 1)
    print("Signed pairs in the 80-site block:", check_full_block())
    no = [((0, 1, 2), signs, 1) for signs in range(4)]
    yes = [((0, 1, 2), 0, 1), ((0, 2, 3), 2, 1), ((1, 2, 3), 1, 1), ((0, 1, 3), 5, 1)]
    for old, n in ((no, 3), (yes, 4)):
        minimum, words = small_lift(old, n, 81*n)
        print("Hidden lift optimum and raw words compared:", minimum, words)
