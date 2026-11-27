"""Exact controls for balanced occupations, native cubic moments and pinning."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product


def det(matrix):
    rows = [list(r) for r in matrix]
    value = F(1)
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return F(0)
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            value = -value
        value *= rows[j][j]
        for i in range(j+1, len(rows)):
            t = rows[i][j] / rows[j][j]
            for k in range(j+1, len(rows)):
                rows[i][k] -= t * rows[j][k]
    return value


def cylinder(kernel, sites, values):
    matrix = [[kernel[i][j] - (i == j and not b) for j in sites]
              for i, b in zip(sites, values)]
    return (-1)**values.count(0) * det(matrix)


def latin_matrix(q, use_carry):
    # Integral entries of 2A in the physical basis.
    h = q // 2
    assert h % 2 and q == 2*h
    a = [[0]*(3*q) for _ in range(3*q)]
    for i in range(h):
        targets = [(-1)**((2*i + h*(u+v))//q) for u, v in product(range(2), repeat=2)]
        majority = 1 if sum(targets) > 0 else -1
        ab_sign = (-1)**((2*i)//h) * (majority if use_carry else 1)
        for u, v in product(range(2), repeat=2):
            for first, second, sign in [
                (i+h*u, q+i+h*v, ab_sign),
                (i+h*u, 2*q+(2*i)%h+h*v, (-1)**u),
                (q+i+h*u, 2*q+(2*i)%h+h*v, (-1)**(u+v)),
            ]:
                a[first][second] = a[second][first] = sign
    return a


def latin_checks():
    total = 0
    for q in (2, 6, 10, 14, 18, 22):
        for carry in (False, True):
            a = latin_matrix(q, carry)
            assert all(sum(v*w for v, w in zip(u, row)) == 4*(i == j)
                       for i, u in enumerate(a) for j, row in enumerate(a))
            total_loss = F(0)
            for i, j in product(range(q), repeat=2):
                u, v, w = i, q+j, 2*q+(i+j)%q
                edges = (a[u][v], a[v][w], a[w][u])
                rho = -(-1)**((i+j)//q) if carry else -1
                total_loss += (1 - F(sum(t*t for t in edges), 4)
                               + rho*F(edges[0]*edges[1]*edges[2], 4))/8
                total += 1
            target = F(q*q, 8) - (F(7*q, 32) if carry else F(q, 4))
            assert total_loss == target
    return total


def perfect_matchings(sites):
    if not sites:
        yield ()
        return
    i, *rest = sites
    for j in rest:
        if i//2 != j//2:
            for edges in perfect_matchings([k for k in rest if k != j]):
                yield ((i,j),) + edges


def six_modes():
    a = latin_matrix(2, False)
    kernel = [[F(2*(i == j)+a[i][j], 4) for j in range(6)] for i in range(6)]
    sites = range(6)
    law = {w: cylinder(kernel, sites, tuple((w >> i)&1 for i in sites)) for w in range(64)}
    assert sum(law.values()) == 1 and min(law.values()) >= 0
    assert all(p == 0 or w.bit_count() == 3 for w,p in law.items())
    chart = defaultdict(F)
    matches = list(perfect_matchings(list(sites)))
    for edges in matches:
        for bits in product(range(2), repeat=3):
            word = sum((b << i) + ((1-b) << j) for (i,j), b in zip(edges,bits))
            chart[word] += F(1, 8*len(matches))
    assert sum(chart.values()) == 1
    triples = 0
    for chosen in combinations(sites, 3):
        mask = sum(1 << i for i in chosen)
        left, right = defaultdict(F), defaultdict(F)
        for w in range(64):
            left[w & mask] += (law[w]+law[63^w])/2
            right[w & mask] += chart[w]
        for flip in range(64):
            for pat in left:
                assert left[pat ^ (flip & mask)] == right[pat ^ (flip & mask)]
                triples += 1

    restrictions = 0
    def expose(h, prefix, remaining):
        nonlocal restrictions
        if not remaining:
            return
        s = h[0][0]
        rest = [row[1:] for row in h[1:]]
        v = [row[0] for row in h[1:]]
        next_kernel = {}
        for b in (0,1):
            if (s if b else 1-s) == 0:
                continue
            factor = -1/s if b else 1/(1-s)
            next_kernel[b] = [[x + factor*v[i]*v[j] for j,x in enumerate(row)]
                              for i,row in enumerate(rest)]
        if len(next_kernel) == 2:
            zero, one = next_kernel[0], next_kernel[1]
            diag = [zero[i][i] - one[i][i] for i in range(len(zero))]
            assert all(d >= 0 for d in diag) and sum(diag) <= 1
            for size in range(1, min(3, len(zero))+1):
                for c in combinations(range(len(zero)), size):
                    for vals in product((0,1), repeat=size):
                        change = abs(cylinder(zero, c, vals)-cylinder(one, c, vals))
                        assert change <= sum(diag[i] for i in c)
                        restrictions += 1
        for b,h2 in next_kernel.items():
            new_prefix = prefix + (b,)
            weights = [(w,p) for w,p in law.items()
                       if all((w >> i)&1 == t for i,t in enumerate(new_prefix))]
            denom = sum(p for _,p in weights)
            assert denom > 0
            assert all(sum(p for w,p in weights if w >> (len(new_prefix)+i) & 1)/denom
                       == h2[i][i] for i in range(len(h2)))
            expose(h2,new_prefix,remaining-1)
    expose(kernel, (), 6)
    return triples, restrictions


def complex_cycle():
    # In size three direct permutation expansion is exact on these dyadics.
    def small_det(matrix):
        t = 0
        for p in permutations(range(3)):
            s = (-1)**sum(i < j and p[i] > p[j] for i in range(3) for j in range(3))
            t += s*matrix[0][p[0]]*matrix[1][p[1]]*matrix[2][p[2]]
        return t
    for z in (1j/4, (1+1j)/4, (-1+1j)/4):
        a = [[0, 0.25, z.conjugate()], [0.25, 0, 0.25], [z, 0.25, 0]]
        assert all(sum(map(abs,row)) < 1 for row in a)
        probs = {}
        for bits in product((0, 1), repeat=3):
            matrix = [[(a[i][j]+(i == j))/2 - (i == j and not bits[i])
                       for j in range(3)] for i in range(3)]
            probs[bits] = (-1)**bits.count(0)*small_det(matrix)
        assert all(p.imag == 0 and p.real >= 0 for p in probs.values()) and sum(probs.values()) == 1
        cubic = sum((-1)**bits.count(0)*p for bits,p in probs.items())
        assert cubic == small_det(a) == z.real/8


if __name__ == '__main__':
    complex_cycle()
    signed, pins = six_modes()
    print('Signed symmetric triple atom checks:', signed)
    print('Rank-one conditional cylinder bounds:', pins)
    print('Native Latin cells across both calibrations:', latin_checks())
    print('Complex Hermitian cycle controls:', 3)
