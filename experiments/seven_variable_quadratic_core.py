"""A zero-wedge seven-bit triple with a uniform pivot and no robust six-bit restriction."""

from collections import Counter
from itertools import product
from random import Random

from quadratic_pair_dichotomy import Forms, image, parity, rank, solve_columns


SPACE = Forms(7)
FORMS = (135680, 278529, 3248)
F = tuple(sum(SPACE.value(f, x) << j for j, f in enumerate(FORMS)) for x in range(128))
U = (13, 36, 82)
X = (1, 2, 4, 16)
# For every hyperplane ker h, at least one of these ambient linear perturbations misses a target there.
TESTS = (
    (20,119,7), (6,67,13), (90,67,27), (76,58,44), (10,37,56), (8,98,61),
    (106,36,101), (114,33,98), (92,85,55), (22,4,36), (120,122,96), (44,57,41),
    (106,80,96), (45,115,70), (21,16,12), (122,116,95), (101,84,18), (11,57,4),
    (50,44,23), (121,108,71), (34,52,65), (75,15,68), (118,5,81),
)


def bit_values(mask, x):
    return sum(parity(row & x) << i for i, row in enumerate(mask))


def matrix_columns(m):
    return tuple((m >> (3*i)) & 7 for i in range(3))


def matrix_at(x):
    return sum((F[x ^ u] ^ F[x]) << (3*i) for i, u in enumerate(U))


def check_counterexample():
    radicals = []
    for k in range(1, 8):
        m = SPACE.polar_rows(image(FORMS, k))
        assert rank(m) == 6
        radicals.append(next(v for v in range(1, 128) if not image(m, v)))
    assert radicals == [1, 8, 45, 16, 99, 78, 25] and image(radicals, 127) == 0
    # Independent top coefficient check on all seven coordinate hyperplanes.
    for j in range(7):
        assert sum(F[x] == 7 for x in range(128) if not (x & (1 << j))) % 2 == 0
    perturbed = [[q ^ bit_values(m, x) for x, q in enumerate(F)] for m in TESTS]
    for row in perturbed:
        assert len(set(row)) == 8
    certificates = 0
    for h in range(1, 128):
        support = [x for x in range(128) if not parity(h & x)]
        assert len(support) == 64
        witnessed = sum(len({table[x] for x in support}) < 8 for table in perturbed)
        assert witnessed > 0
        certificates += witnessed
    return certificates


def test_dual_formula(basis):
    primal = {image(basis, x) for x in range(1 << len(basis))}
    assert len(primal) == 1 << len(basis)
    dual = [v for v in range(512) if all(not parity(v & m) for m in basis)]
    by_rank = {r: [v for v in dual if rank(matrix_columns(v)) == r] for r in range(4)}
    checks = by_rank[1] + by_rank[1] + by_rank[3]
    cosets = sorted({min(m ^ v for v in primal) for m in range(512)})
    counts = Counter()
    for t in cosets:
        weight = sum(parity(t & v) for v in checks)
        actual = sum(rank(matrix_columns(v ^ t)) == 3 for v in primal)
        formula = 256*int(t in primal) + (1 << len(basis))*(10-len(checks)+2*weight)
        assert 32*actual == formula
        counts[actual] += 1
    return by_rank, counts


def solve_couplings(rng):
    total = 0
    for n in range(1, 13):
        for _ in range(6):
            coupling = [rng.randrange(1 << (3*n)) for _ in range(7*n)]
            target = rng.randrange(1 << (3*n))
            def linear(site, word):
                return image(coupling[7*site:7*site+7], word)
            def original(words):
                result = 0
                for i, word in enumerate(words):
                    result ^= (F[word] << (3*i)) ^ linear(i, word)
                return result
            offsets, columns = [], []
            for i in range(n):
                mask = (1 << (3*i+3))-1
                for xbits in range(16):
                    z = image(X, xbits)
                    trial = [((F[z ^ u] ^ F[z]) << (3*i)) ^ linear(i, u) for u in U]
                    if rank([v & mask for v in columns+trial]) == 3*i+3:
                        offsets.append(z)
                        columns.extend(trial)
                        break
                assert len(offsets) == i+1
            coeffs = solve_columns(columns, target ^ original(offsets))
            result = [z ^ image(U, (coeffs >> (3*i)) & 7) for i, z in enumerate(offsets)]
            assert original(result) == target
            total += 1
    return total


def main():
    certificates = check_counterexample()
    assert rank(U + X) == 7
    for u, v in product(U, repeat=2):
        assert F[u] ^ F[v] ^ F[u ^ v] == 0
    basis = [matrix_at(x) ^ matrix_at(0) for x in X]
    assert matrix_at(0) == 260 and basis == [416, 270, 196, 25]
    by_rank, counts = test_dual_formula(basis)
    assert [len(by_rank[r]) for r in range(4)] == [1,0,21,10]
    assert by_rank[3] == [87,92,183,188,241,250,307,382,405,467] and rank(by_rank[3]) == 5
    assert counts == {4: 15, 6: 15, 8: 1, 10: 1}
    rng = Random(194425)
    codes = 0
    for d in range(10):
        for _ in range(4):
            generators = []
            for _ in range(d):
                v = rng.randrange(512)
                while rank(generators+[v]) == len(generators):
                    v = rng.randrange(512)
                generators.append(v)
            test_dual_formula(generators)
            codes += 1
    systems = solve_couplings(rng)
    print('7 rank-six radicals; 127 hyperplanes covered by 23 fixed affine perturbations;',
          certificates, 'direct non-onto tables')
    print('translation cosets by available pivots:', dict(sorted(counts.items())),
          ';', codes, 'additional dual-formula matrix codes;', systems, 'verified dense witnesses')


if __name__ == '__main__':
    main()
