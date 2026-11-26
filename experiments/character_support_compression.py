"""Check binary Galois character moment tables independently from the exterior rank bound."""
from fractions import Fraction
from itertools import product
from math import prod
from semilinear_shift_grouping import independent


def subsets(mask):
    subset = mask
    while True:
        yield subset
        if not subset:
            return
        subset = (subset-1) & mask


def character_table(n, accepting):
    table = 0
    for word in accepting:
        mask = sum(1 << (2*i+(word >> i & 1)) for i in range(n))
        for point in subsets(mask):
            table ^= 1 << point
    return table


def moment_table(n, a):
    return tuple(sum((a >> point & 1) for point in range(1 << (2*n)) if point & mask == mask) % 2
                 for mask in range(1 << (2*n)) if mask.bit_count() <= n)


def original_sign(n, H, accepting):
    answer = 0
    for word in accepting:
        selected = [2*i+(word >> i & 1) for i in range(n)]
        cols = [sum(((row >> j) & 1) << k for k, row in enumerate(H)) for j in selected]
        answer ^= len(independent(cols)) == n
    return int(answer)


def kernel_mask(n, rows):
    return sum(1 << v for v in range(1 << (2*n)) if all((r & v).bit_count() % 2 == 0 for r in rows))


def coset_tests():
    counts = []
    for n in (1, 2):
        masks = [kernel_mask(n, h) for h in product(range(1 << (2*n)), repeat=n)]
        index = {}
        for a in range(1 << (1 << (2*n))):
            signature = moment_table(n, a)
            index[signature] = min(index.get(signature, 1 << (2*n)), a.bit_count())
        local = []
        for truth in range(1 << (1 << n)):
            W = [s for s in range(1 << n) if truth >> s & 1]
            a = character_table(n, W)
            w = index[moment_table(n, a)]
            assert not W or w >= 1 << n
            if len(W) == 1:
                assert w == 1 << n
            if n == 2 and set(W) == {0, 3}:
                assert w == 6
            responses = [(a & mask).bit_count() % 2 for mask in masks]
            assert responses == [original_sign(n, h, W) for h in product(range(1 << (2*n)), repeat=n)]
            local.append(w)
        distinct = len(independent(masks))
        moments = sum(mask.bit_count() <= n for mask in range(1 << (2*n)))
        assert distinct == moments
        counts.append((len(index), len(local), distinct, sorted(set(local))))
    return counts


def wedge_rank(variables, terms):
    coords = {}
    columns = []
    for mask in range(1 << variables):
        result = 0
        for term in terms:
            if not mask & term:
                i = coords.setdefault(mask | term, len(coords))
                result ^= 1 << i
        columns.append(result)
    return len(independent(columns))


def rank_tests():
    out = []
    for m in (1, 2, 3):
        terms = [sum(3 << (4*i+2*z) for i,z in enumerate(w)) for w in product((0,1),repeat=m)]
        support = sum(sum((v & term) == term for term in terms) % 2 for v in range(1 << (4*m)))
        rank = wedge_rank(4*m, terms)
        assert rank == support == 6**m
        out.append(rank)
    for n in range(1, 101):
        p = prod(1-Fraction(1,1 << i) for i in range(1,n+1))
        q = 2*p*(1-p)
        assert q-p <= Fraction(1,8) and Fraction(1,2)-q <= Fraction(1,8)
    return out


def cut_rank_tests():
    checks = 0
    for n in (2, 3):
        for truth in range(1 << (1 << n)):
            terms = [sum(1 << (2*i+(word >> i & 1)) for i in range(n))
                     for word in range(1 << n) if truth >> word & 1]
            total = 0
            for cut in range(1 << n):
                ys = list(subsets(((1 << n)-1) ^ cut))
                rows = [sum((truth >> (x | y) & 1) << i for i,y in enumerate(ys)) for x in subsets(cut)]
                total += len(independent(rows))
            assert total == wedge_rank(2*n, terms)
            checks += 1
    n = 3
    truth = [w for w in range(1 << n) if w.bit_count() % 2]
    assert character_table(n,truth).bit_count() == 16
    return checks


if __name__ == '__main__':
    print('moment classes, truth sets, query ranks, minima', coset_tests())
    print('equality minima', rank_tests())
    print('all-cut rank identities', cut_rank_tests())
