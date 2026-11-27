"""Exact controls for fractional affine-slice repairs and elementary pin obstructions."""

from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from compact_incidence_modes import rref
from witness_pencils import rank


def sign(x):
    return -1 if x.bit_count() % 2 else 1


def support(values):
    return {a for a in range(1, len(values))
            if sum(v*sign(a & z) for z, v in enumerate(values))}


def price(columns):
    """Enumerate basic equilibria of a tiny matrix game with simplex column weights."""
    cols = list(dict.fromkeys(tuple(c) for c in columns))
    n = len(cols[0])
    best = None
    minimizers = []
    for k in range(1, min(n, len(cols))+1):
        for indices in combinations(range(len(cols)), k):
            for active in combinations(range(n), k):
                rows = [[1]*k+[0, 1]]
                rows.extend([[cols[j][z] for j in indices]+[-1, 0] for z in active])
                reduced, pivots = rref(rows, k+1)
                if len(pivots) != k+1:
                    continue
                solution = [row[-1] for row in reduced]
                weights, value = solution[:-1], solution[-1]
                if min(weights) <= 0 or any(sum(w*cols[j][z] for w, j in zip(weights, indices)) > value
                                             for z in range(n)):
                    continue
                law = tuple((j, w) for j, w in zip(indices, weights))
                if best is None or value < best:
                    best, minimizers = value, [law]
                elif value == best and law not in minimizers:
                    minimizers.append(law)
    assert best is not None
    return best, minimizers


def translation_games():
    rng = Random(311)
    quarters = range(4)
    permutes = [list(quarters), [0, 2, 1, 3]]
    reduced_cases = 0
    cases = []
    for _ in range(14):
        cases.append(([rng.randrange(3) for _ in quarters], [rng.randrange(3) for _ in quarters]))
    # Force nontrivial translation groups and a genuinely different linear part.
    cases += [([1, 3, 1, 3], [0, 0, 2, 2]), ([0, 3, 1, 2], [1]*4),
              ([0, 0, 0, 3], [0, 1, 0, 2])]
    for f0, f1 in cases:
        s1 = support(f1)
        G = [g for g in quarters if all(sign(g & a) == 1 for a in s1)]
        for menu in (permutes[:1], permutes):
            raw, reduced = [], []
            for L in menu:
                cols = [tuple(f0[L[z ^ h]]-f1[z] for z in quarters) for h in quarters]
                raw.extend(cols)
                averaged = {tuple(sum(Q(cols[h ^ g][z]) for g in G)/len(G) for z in quarters)
                            for h in quarters}
                H = {a for a in support([f0[L[z]] for z in quarters])
                     if all(sign(a & g) == 1 for g in G)}
                assert len(averaged) <= 1 << rank(H)
                reduced.extend(averaged)
            assert price(raw)[0] == price(reduced)[0]
            reduced_cases += len(set(reduced)) < len(set(raw))
    return 2*len(cases), reduced_cases


def forbid(bad):
    return tuple(-(i+1) if (bad >> i) & 1 else i+1 for i in range(3))


def raw(w, rows):
    return sum(all((w >> (abs(i)-1)) & 1 == int(i < 0) for i in row) for row in rows)


def fractional_controls():
    # Bit order: pivot s at bit zero; v then u.
    rows = [forbid(0b110)]*3+[forbid(0b011)]+[forbid(0b111)]*2
    f0 = [raw(2*z, rows) for z in range(4)]
    f1 = [raw(2*z+1, rows) for z in range(4)]
    assert f0 == [0, 0, 0, 3] and f1 == [0, 1, 0, 2]
    cols = [tuple(f0[z ^ h]-f1[z] for z in range(4)) for h in range(4)]
    assert price(cols) == (0, [((0, Q(2, 3)), (2, Q(1, 3)))])
    assert min(max(col) for col in cols) == 1
    # Both padded clauses of s => v=0 and both of !s => u=0.
    rows = [forbid(v) for v in (0b100, 0b110, 0b011, 0b111)]
    slice0 = [raw(2*z, rows) for z in range(4)]
    slice1 = [raw(2*z+1, rows) for z in range(4)]
    for source, target in ((slice0, slice1), (slice1, slice0)):
        translations = [tuple(target[z ^ h]-source[z] for z in range(4)) for h in range(4)]
        swap = tuple(target[((z & 1) << 1) | (z >> 1)]-source[z] for z in range(4))
        assert price(translations)[0] == Q(1, 2)
        assert price(translations+[swap])[0] == 0
    # The equality has unbounded global Fourier rank and independent two-site bags.
    b = 5
    count = 0
    for states in product(range(4), repeat=b):
        keep = sum(f0[z] for z in states)
        flip = sum(f0[z ^ 2] for z in states)
        old = sum(f1[z] for z in states)
        assert 2*keep+flip == 3*old and min(keep, flip) <= old
        count += 1
    common = set()
    for j in range(b):
        common.update(a << (2*j) for a in support(f0) & support(f1))
    assert rank(common) == 2*b
    return count, rank(common)


def small_orbits():
    checks = 0
    # Exhaust 127 choices of observable characters on a three-bit shift space.
    for used in range(1, 1 << 7):
        targets = [a+1 for a in range(7) if (used >> a) & 1]
        left = targets[:]
        span = {0}
        while left:
            best = max(range(8), key=lambda g: sum(sign(g & a) == -1 for a in left))
            survivors = [a for a in left if sign(a & best) != -1]
            assert 2*len(survivors) <= len(left)
            left = survivors
            span |= {g ^ best for g in span}
        assert len(span) <= 2*len(targets)
        assert all(sum(sign(a & g) for g in span) == 0 for a in targets)
        checks += 1
    return checks


def unary_maps():
    def transform(x, local):
        return sum(((a & ((x >> i) & 1)) ^ b) << i for i, (a, b) in enumerate(local))
    types = list(product(range(2), repeat=2))
    count = 0
    for f in range(8):
        masses = [0 if x == f else (2 if (x ^ f).bit_count() == 1 else 1) for x in range(8)]
        assert sum(masses) == 10
        assert all(sum(c for x, c in enumerate(masses) if (x >> i) & 1) == 5 for i in range(3))
        for local in product(types, repeat=3):
            ok = all(not c or transform(x, local) != f for x, c in enumerate(masses))
            protects = any(a == 0 and b != (f >> i) & 1 for i, (a, b) in enumerate(local))
            assert ok == (protects or all(v == (1, 0) for v in local))
            count += 1
    keep = [local for local in product(types, repeat=3)
            if all(not (transform(x, local).bit_count() % 2) for x in (0, 3, 5, 6))]
    assert len(keep) == 8 and all(len({a for a, _ in local}) == 1 for local in keep)
    return count, len(keep)


def gauge_check(n):
    scopes = [(0, 1, 2, 0)]
    if n == 4:
        scopes.extend([(0, 2, 3, 1), (0, 1, 3, 5)])
    edges = [(i, n+i) for i in range(n)]+[(n+i, (i+1) % n) for i in range(n)]
    basebits = 2*n
    flip = (1 << basebits)-1
    data = {}
    for base in range(1 << basebits):
        counts = 0
        for a, b, c, phase in scopes:
            triple = sum(((base >> i) & 1) << k for k, i in enumerate((a, b, c))) ^ phase
            counts += triple in (0, 7)
        expected = sum((((base >> a) ^ (base >> b)) & 1) << j for j, (a, b) in enumerate(edges))
        data[base] = counts, expected
    solutions = []
    cases = 0
    for base, (loss, expected) in data.items():
        newbase = base ^ flip if base & 1 else base
        newloss, newexpected = data[newbase]
        assert not (newbase & 1)
        for private in range(1 << len(edges)):
            assert loss+(private ^ expected).bit_count() == newloss+(private ^ newexpected).bit_count()
            cases += 1
        if loss == 0:
            solutions.append(base | (expected << basebits))
    for j, (a, b) in enumerate(edges):
        words = {sum(((v >> i) & 1) << k for k, i in enumerate((a, b, basebits+j)))
                 for v in solutions}
        assert words == {0, 3, 5, 6}
    assert 2*sum(not (s & 1) for s in solutions) == len(solutions)
    return n, cases, len(solutions)


def price_hardness():
    records = []
    for forbidden in ((0,), (0, 2, 5, 7), tuple(range(8))):
        old = [forbid(f) for f in forbidden]
        n, m = 3, len(old)
        pivot = n+m+1
        rows, target = [], []
        degrees = [0]*(n+m)
        for j, (a, b, c) in enumerate(old):
            y = n+1+j
            rows.extend([(pivot, a, y), (-y, b, c)])
            target.extend([(a, y), (-y, b, c)])
            for x in (a, y, -y, b, c):
                degrees[abs(x)-1] += 1
        for i, count in enumerate(degrees, 1):
            guard = 1 + (i % (n+m))
            for _ in range(count):
                rows.extend([(-pivot, -i, guard), (-pivot, -i, -guard)])
        assert len(rows) == 12*m and all(len(set(map(abs, row))) == 3 for row in rows)
        widths = range(1 << (n+m))
        f0 = [raw(z, rows) for z in widths]
        f1 = [raw(z | (1 << (pivot-1)), rows) for z in widths]
        for w in range(1 << n):
            assert min(f0[w::1 << n]) == raw(w, old)
        assert f1[0] == 0
        penalties = [sum(d for i, d in enumerate(degrees) if (z >> i) & 1) for z in widths]
        assert all(f1[z] >= penalties[z] for z in widths)
        lower = min(f0)
        if not lower:
            h = f0.index(0)
            assert max(f0[z ^ h]-f1[z] for z in widths) == 0
            assert all(f0[z ^ h] <= penalties[z] for z in widths)
            # The first true literal of each target row gives the local
            # inequality on every pattern, so this also certifies the LP price.
            for row in target:
                sites = sorted({abs(i)-1 for i in row})
                guard = next(abs(i)-1 for i in row if bool(h & (1 << (abs(i)-1))) == (i > 0))
                for values in product((0, 1), repeat=len(sites)):
                    z = sum(v << site for site, v in zip(sites, values))
                    assert raw(z ^ h, [row]) <= ((z >> guard) & 1)
        else:
            assert all(f0[h]-f1[0] >= lower for h in widths)
        records.append((m, len(rows), len(widths), lower))
    return records


if __name__ == "__main__":
    print("full/quotient games and strict compressions:", translation_games())
    print("five-bag fractional input words and surviving Fourier rank:", fractional_controls())
    print("uniform small shift supports:", small_orbits())
    print("single-clause unary tests and allowed XOR substitutions:", unary_maps())
    print("gauge controls (old sites, entire raw cube, true words):", [gauge_check(n) for n in (3, 4)])
    print("pin-price gap compiler (old rows, proper rows, slice words, exact target minimum):",
          price_hardness())
