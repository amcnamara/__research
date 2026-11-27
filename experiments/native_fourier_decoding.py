"""Exact native Fourier filters, syndrome recovery, and phase-entropy controls."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def apply_rows(rows):
    rows = [list(map(F, row)) for row in rows]
    for col in range(4):
        pivot = next((j for j in range(col, 4) if rows[j][col]), None)
        if pivot is None:
            return None
        rows[col], rows[pivot] = rows[pivot], rows[col]
        fac = rows[col][col]
        rows[col] = [entry / fac for entry in rows[col]]
        for j in range(4):
            if j != col:
                factor = rows[j][col]
                rows[j] = [a-factor*b for a, b in zip(rows[j], rows[col])]
    return tuple(row[-1] for row in rows)


def check_entropy_polytope():
    constraints = [(1,0,0,0,F(3,4)), (1,1,0,0,F(5,6)), (-1,1,0,0,0),
                   (0,-1,1,0,0), (0,0,-1,1,0), (0,0,0,-1,0)]
    found = set()
    for active in combinations(constraints, 3):
        vertex = apply_rows([(1,1,1,1,1), *active])
        if vertex and all(sum(a*b for a,b in zip(row,vertex)) <= row[-1] for row in constraints):
            found.add(tuple(12*x for x in vertex))
    expected = {(3,3,3,3), (4,4,4,0), (5,5,1,1), (5,5,2,0), (8,2,2,0), (9,1,1,1)}
    assert found == expected
    # exp(-12 H) is proportional to product of count^count.
    assert max(expected, key=lambda row: prod(a**a for a in row)) == (9,1,1,1)


def character(a, b):
    return (-1)**((a & b).bit_count() % 2)


def check_phases():
    cases = 0
    for forbidden in range(4):
        for phases in product((1, 1j, -1, -1j), repeat=3):
            iterator = iter(phases)
            local = [0 if value == forbidden else next(iterator) for value in range(4)]
            # Gaussian integers here are all exact in binary floating point.
            coords = [sum(character(y, u)*local[y] for y in range(4)) for u in range(4)]
            counts = sorted((int(v.real**2+v.imag**2) for v in coords), reverse=True)
            assert sum(counts) == 12 and counts[0] <= 9 and sum(counts[:2]) <= 10
            cases += 1
    return cases


def endpoint_mask(scope, label):
    i,j,k = scope
    pair1 = (1<<i) ^ (1<<j) if label & 1 else 0
    pair2 = (1<<i) ^ (1<<k) if label & 2 else 0
    return pair1 ^ pair2


def relative(word, scope):
    i,j,k = (word >> v & 1 for v in scope)
    return (i ^ j) + 2*(i ^ k)


def check_host(scopes, forbidden, lam):
    sites = max(max(s) for s in scopes)+1
    tests = len(scopes)
    # Drop the common normalization. Fourier coefficients use the conventional 1/4.
    base = [(3+lam)/4]+[(lam-1)/4]*3
    local = [[base[u]*character(u, b) for u in range(4)] for b in forbidden]
    norm = sum(a*a for a in base)
    beta = sum(abs(base[u]*base[u^1]) for u in range(4)) / norm
    fibers = {}
    kernel = []
    for labels in product(range(4), repeat=tests):
        boundary = 0
        for scope, u in zip(scopes, labels):
            boundary ^= endpoint_mask(scope, u)
        amplitude = prod(coeff[u] for coeff, u in zip(local, labels))
        fibers.setdefault(boundary, []).append((amplitude, sum(bool(u) for u in labels)))
        if boundary == 0:
            kernel.append(labels)
    square_mass = norm**tests
    assert sum(a*a for values in fibers.values() for a,_ in values) == square_mass
    overlap = sum(beta**sum(bool(u) for u in labels) for labels in kernel)
    cross = sum(sum(abs(a) for a,_ in values)**2 - sum(a*a for a,_ in values)
                for values in fibers.values()) / square_mass
    assert overlap == 1 + cross
    rejected = distance = F(0)
    representatives = {}
    for boundary, values in fibers.items():
        amp, best_weight = max(values, key=lambda item: abs(item[0]))
        representatives[boundary] = amp
        assert best_weight == min(weight for _,weight in values)
        rejected += sum(a*a for a,_ in values) - amp*amp
        distance += (sum(a for a,_ in values) - amp)**2
    assert 2*rejected <= square_mass*cross
    assert distance <= square_mass*cross
    assert overlap >= (1+3*beta)**tests / len(fibers)
    sums = {b:sum(a for a,_ in values) for b,values in fibers.items()}
    squared_sum = F(0)
    one_norm = sum(abs(a) for a in base)**tests
    for word in range(2**sites):
        loss = sum(relative(word, scope) == b for scope, b in zip(scopes, forbidden))
        assert sum(character(word, b)*f for b,f in sums.items()) == lam**loss
        branch = sum(character(word, b)*a for b,a in representatives.items())
        assert abs(branch) <= one_norm
        squared_sum += branch*branch
    assert squared_sum == 2**sites * (square_mass-rejected)
    return 2**sites


def check_local_overlap():
    # Rational amplitude numerators with fourth-root phases, lambda=0, 1/2, 1.
    overlap_checks = 0
    for forbidden in range(3):
        laws = set()
        for z in product((1, 1j, -1, -1j), repeat=3):
            coeffs = [forbidden, *(2*phase for phase in z)]
            transformed = [sum(character(y, u)*coeffs[y] for y in range(4)) for u in range(4)]
            laws.add(tuple(int(t.real**2 + t.imag**2) for t in transformed))
        total = 4*(12+forbidden**2)
        a = F((2-forbidden)**2, 2*(12+forbidden**2))
        for left, right in product(laws, repeat=2):
            for d in (1, 2, 3):
                for f in (1, 2, 3):
                    err = F(sum(min(left[i]*right[j], left[i^d]*right[j^f])
                                for i,j in product(range(4), repeat=2)), 2*total**2)
                    assert err >= 2*a*a
                    overlap_checks += 1
    return overlap_checks


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            bit = v.bit_length()-1
            if bit not in pivots:
                pivots[bit] = v
                break
            v ^= pivots[bit]
    return len(pivots)


def check_cycle_rank():
    blocks = tuple(combinations(range(4), 3))
    checked = 0
    for scopes in product(blocks, repeat=3):
        pairs = [[endpoint_mask(scope, u) for u in (1, 2, 3)] for scope in scopes]
        best = []
        kernel = []
        for choices in product(range(4), repeat=len(scopes)):
            selected = [row[u-1] for u,row in zip(choices,pairs) if u]
            if len(selected) > len(best) and rank(selected) == len(selected):
                best = selected
            syndrome = 0
            for v in selected:
                syndrome ^= v
            if syndrome == 0:
                kernel.append(sum(u << (2*i) for i,u in enumerate(choices)))
        def polar(x, y):
            transposed = ((x & 21)<<1) ^ ((x & 42)>>1)
            return (transposed & y).bit_count() % 2
        cycle_rank = rank(sum(polar(x,y)<<i for i,y in enumerate(kernel)) for x in kernel)
        assert 2*(len(scopes)-len(best)) <= cycle_rank
        deficit = max(len(sub)-rank(v for i in sub for v in pairs[i])
                      for j in range(4) for sub in combinations(range(3), j))
        assert deficit == len(scopes)-len(best)
        for rhs in product(range(2), repeat=len(best)):
            assert any(all((word & v).bit_count()%2 == b for v,b in zip(best,rhs))
                       for word in range(16))
        checked += 1
    return checked


if __name__ == '__main__':
    check_entropy_polytope()
    overlap_checks = check_local_overlap()
    phases = check_phases()
    words = hosts = 0
    for scopes in [[(0,1,2),(2,3,4)], [(0,1,2),(1,2,3)],
                   [(0,1,2),(1,2,3),(0,2,3)], [(0,1,2),(1,3,4),(0,4,5)]]:
        for forbidden in product(range(4), repeat=len(scopes)):
            for lam in (F(0), F(1,5)):
                words += check_host(scopes, forbidden, lam)
                hosts += 1
    print(f"6 entropy vertices, {phases} phase vectors, {hosts} signed filters, {words} Boolean amplitudes, {check_cycle_rank()} cycle-rank and {overlap_checks} orbit cases passed")
