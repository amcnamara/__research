"""Independent finite checks for adaptive parity extraction and ambiguous mask fibers."""

from fractions import Fraction
from itertools import combinations
from random import Random


def parity(x):
    return x.bit_count() & 1


def insert(basis, row):
    while row:
        pivot = row.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = row
            return True
        row ^= basis[pivot]
    return False


def rank(rows):
    basis = {}
    for row in rows:
        insert(basis, row)
    return len(basis)


def witness_sets():
    cases = 0
    for n in (1, 2, 3):
        count = 1 << n
        for choices in range(1, 1 << count):
            words = [x for x in range(count) if choices >> x & 1]
            d = rank(x ^ words[0] for x in words)
            allowed_pairs = [h + b * count for h in range(count)
                             for b in {parity(x & h) for x in words}]
            assert 2 * count - len(allowed_pairs) == 1 << (n - d)
            # Search directly for the smallest-degree nonzero vanishing polynomial.
            for degree in range(n + 2):
                terms = [s for s in range(2 * count) if s.bit_count() <= degree]
                columns = [sum(1 << i for i, point in enumerate(allowed_pairs)
                               if point & s == s) for s in terms]
                if rank(columns) < len(terms):
                    break
            assert degree == d + 1
            cases += 1
    return cases


def coeff_rows(T, S, j, free):
    rows = {}
    for monomial in T:
        rows[monomial] = rows.get(monomial, 0) ^ (1 << j)
        for i in free:
            extended = monomial | (1 << i)
            rows[extended] = rows.get(extended, 0) ^ (1 << i)
    return [(rows.get(m, 0), int(m in S)) for m in set(rows) | S]


def adaptive_trials():
    cases = steps = 0
    rng = Random(33)
    for n in (2, 4, 6, 48):
        for w in ([rng.getrandbits(n) for _ in range(4)] if n > 6 else range(1 << n)):
            basis = {}
            equations = []
            while len(basis) < n:
                active = [i for i in range(n) if i not in basis]
                j = rng.choice(active)
                free = set(active) - {j}
                # A single monomial may have only one supporting mask in the entire face.
                monomial = sum(1 << i for i in free)
                T = {monomial}
                full_mask = monomial | (1 << j)
                S = {monomial} if parity(full_mask & w) else set()
                rows = coeff_rows(T, S, j, free)
                assert all(parity(mask & w) == bit for mask, bit in rows)
                assert all(all(not (m >> i & 1) for i in basis) for m, _ in rows)
                old_rank = len(basis)
                for mask, bit in rows:
                    equations.append((mask, bit))
                    insert(basis, mask)
                assert len(basis) == old_rank + 1
                steps += 1
            # Recover the word from the equations by elimination, without using w.
            augmented = {}
            for m, bit in equations:
                while m:
                    k = m.bit_length() - 1
                    if k not in augmented:
                        augmented[k] = (m, bit)
                        break
                    a, b = augmented[k]
                    m ^= a
                    bit ^= b
                assert m or bit == 0
            answer = 0
            for i in sorted(augmented):
                m, bit = augmented[i]
                answer |= (bit ^ parity(m & answer)) << i
            assert answer == w
            cases += 1
    return cases, steps


def ball_controls():
    n = 6
    count = 1 << n
    centers = (0, 7, 56, 63)
    cases = 0
    for size in range(1, len(centers) + 1):
        for active in combinations(centers, size):
            words = [x for x in range(count) if any((x ^ u).bit_count() <= 1 for u in active)]
            assert len(words) == size * (n + 1)
            values = []
            for h in range(count):
                signs = [(-1) ** parity(h & x) for x in words]
                assert len(set(signs)) == 1 + bool(h)
                expected = sum((-1) ** parity(u & h) for u in active) * (n + 1 - 2 * h.bit_count())
                assert sum(signs) == expected
                values.append(Fraction(sum(signs), len(words)))
            for corrupt_zero in (False, True):
                g = values.copy()
                if corrupt_zero:
                    g[0] = 0
                coeff = [sum((-1) ** parity(x & h) * val for h, val in enumerate(g)) / count
                         for x in range(count)]
                for x, value in enumerate(coeff):
                    assert value == Fraction(x in words, len(words)) - Fraction(corrupt_zero, count)
                c = Fraction(1, len(words))
                if Fraction(corrupt_zero, count) <= c / 4:
                    assert sum(coeff[x] ** 2 for x in words) >= c / 4
                    assert max(coeff[x] for x in words) >= c / 2
                cases += 1
    return cases


def affine_bases():
    # Each pool entry contains its scope, actual basis representatives and all models.
    rng = Random(881)
    width = 5
    def compress(candidates):
        basis = {}
        reps = []
        for x in sorted(set(candidates)):
            if insert(basis, (1 << width) | x):
                reps.append(x)
        return reps
    def expand(reps, missing):
        if not reps:
            return []
        return reps + [reps[0] | (1 << i) for i in range(width) if missing >> i & 1]
    pool = [(1 << i, [b << i], {b << i}) for i in range(width) for b in (0, 1)]
    for _ in range(120):
        a, b = rng.choices(pool, k=2)
        s, t = a[0], b[0]
        if not (s & t) and rng.randrange(2):
            reps = [x | b[1][0] for x in a[1]] + [a[1][0] | y for y in b[1]]
            truth = {x | y for x in a[2] for y in b[2]}
        else:
            reps = expand(a[1], t & ~s) + expand(b[1], s & ~t)
            truth = {x for x in range(1 << width)
                     if x & ~(s | t) == 0 and (x & s in a[2] or x & t in b[2])}
        kept = compress(reps)
        assert set(kept) <= truth and len(kept) == len(compress(truth))
        pool.append((s | t, kept, truth))
    return len(pool) - 2 * width


if __name__ == "__main__":
    print("All small witness sets, exact minimum consequence degree:", witness_sets())
    print("Adaptive singleton-support recoveries and independent rows:", *adaptive_trials())
    print("Ball unions, normalized Walsh and perturbed spectra:", ball_controls())
    print("Decomposable gate affine bases checked against all models:", affine_bases())
