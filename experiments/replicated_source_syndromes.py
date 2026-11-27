"""Exact checks of the affine charts, phase queries and conditioned word laws."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def parity(value):
    return value.bit_count() % 2


def xor_all(values):
    result = 0
    for value in values:
        result ^= value
    return result


def features(scopes):
    faces = set()
    for scope in scopes:
        for size in range(1, 4):
            faces.update(sum(1 << i for i in subset) for subset in combinations(scope, size))
    return sorted(faces, key=lambda mask: (mask.bit_count(), mask))


def local_row(word, scope):
    return sum(((word >> i) & 1) << p for p, i in enumerate(scope))


def errors(word, scopes, forbidden):
    return sum((local_row(word, scope) == f) << j
               for j, (scope, f) in enumerate(zip(scopes, forbidden)))


def monomials(word, faces):
    return sum(((word & mask) == mask) << j for j, mask in enumerate(faces))


def charts(n, scopes):
    neighbors = [set() for _ in range(n)]
    for scope in scopes:
        for i in scope:
            neighbors[i].update(set(scope)-{i})
    colors = []
    for i in range(n):
        blocked = neighbors[i].copy()
        for j in neighbors[i]:
            blocked.update(neighbors[j])
        used = {colors[j] for j in blocked if j < i}
        colors.append(next(k for k in range(n) if k not in used))
    delta = max(map(len, neighbors))
    for c in range(max(colors)+1):
        free = [i for i in range(n) if colors[i] == c]
        for size in range(3):
            for positions in combinations(range(delta), size):
                fixed = 0
                for i in free:
                    ordered = sorted(neighbors[i])
                    fixed |= sum(1 << ordered[j] for j in positions if j < len(ordered))
                yield fixed, free


def basis(columns):
    pivots = {}
    for j, col in enumerate(columns):
        mask = 1 << j
        while col:
            i = col.bit_length()-1
            if i not in pivots:
                pivots[i] = col, mask
                break
            value, used = pivots[i]
            col ^= value
            mask ^= used
    return pivots


def preimage(pivots, target):
    seed = 0
    while target:
        j = target.bit_length()-1
        if j not in pivots:
            return None
        value, used = pivots[j]
        target ^= value
        seed ^= used
    return seed


def linearize(copies, output):
    base = xor_all(output(fixed) for fixed, _ in copies)
    indices = [(j, i) for j, (_, free) in enumerate(copies) for i in free]
    cols = [output(copies[j][0]) ^ output(copies[j][0] ^ (1 << i)) for j, i in indices]
    return base, indices, cols


def deterministic_charts():
    cases = 0
    patterns = [(3, [(0, 1, 2)]), (5, [(0, 1, 2), (1, 2, 3), (2, 3, 4)]),
                (7, [(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 5, 6), (3, 4, 6)])]
    for n, scopes in patterns:
        faces = features(scopes)
        copies = list(charts(n, scopes))
        if len(copies) % 2 == 0:
            copies.append((0, []))
        base, idx, cols = linearize(copies, lambda x: monomials(x, faces))
        pivots = basis(cols)
        assert len(pivots) == len(faces)
        if n == 3:
            targets = range(1 << len(faces))
        else:
            targets = [((1234567*i) ^ (i << 11) ^ (i*i << 3)) % (1 << len(faces))
                       for i in range(128)]
        for target in targets:
            seed = preimage(pivots, target ^ base)
            words = [x for x, _ in copies]
            for j, (copy, site) in enumerate(idx):
                if seed >> j & 1:
                    words[copy] ^= 1 << site
            assert xor_all(monomials(x, faces) for x in words) == target
            cases += 1

        # Prescribe any base word's singleton/pair parities and all raw errors zero.
        for x0, sign in product(range(min(16, 1 << n)), range(8)):
            forbidden = [(sign+j*j) % 8 for j in range(len(scopes))]
            output = lambda w: monomials(w, faces)
            target = output(x0)
            for j, scope in enumerate(scopes):
                if local_row(x0, scope) == forbidden[j]:
                    target ^= 1 << faces.index(sum(1 << v for v in scope))
            seed = preimage(pivots, target ^ base)
            words = [x for x, _ in copies]
            for j, (copy, site) in enumerate(idx):
                if seed >> j & 1:
                    words[copy] ^= 1 << site
            assert xor_all(errors(w, scopes, forbidden) for w in words) == 0
            assert xor_all(words) == x0
            for i, mask in enumerate(faces):
                if mask.bit_count() <= 2:
                    assert parity(xor_all(output(w) for w in words) & (1 << i)) == int((x0 & mask) == mask)
            cases += 1
    return cases


def mass_by_chart():
    # Two rounds, one free site per copy. Directly condition on every frozen chart.
    scopes = [(0, 1, 2)]
    free = [0, 1, 2]*2
    options = [[x for x in range(8) if not (x >> i & 1)] for i in free]
    output = lambda x: x | (errors(x, scopes, [5]) << 3)
    good = 0
    extra = 0
    total_mass = Counter()
    bad_mass = Counter()
    for fixed in product(*options):
        copies = [(x, [i]) for x, i in zip(fixed, free)]
        base, _, cols = linearize(copies, output)
        pivots = basis(cols)
        defect = 4 - len(pivots)
        extra += (1 << defect)-1
        good += defect == 0
        for syndrome in range(16):
            if preimage(pivots, syndrome ^ base) is not None:
                total_mass[syndrome] += 1 << defect
                if defect:
                    bad_mass[syndrome] += 1 << defect
        # Every possible unknown four-bit mask gives precisely the derivative record.
        for mask in range(16):
            record = tuple(parity(mask & col) for col in cols)
            for p, (x, i) in enumerate(zip(fixed, free)):
                sign = (-1)**parity(mask & output(x))
                flipped = (-1)**parity(mask & output(x ^ (1 << i)))
                assert (sign-flipped if record[p] else sign+flipped) == 2*sign
    charts_count = 4**len(free)
    for syndrome in range(16):
        assert total_mass[syndrome] == good + bad_mass[syndrome]
        assert abs(total_mass[syndrome]-charts_count) <= extra
        assert bad_mass[syndrome] <= 2*extra
    return good, charts_count


def convolve(left, right):
    result = Counter()
    for u, a in left.items():
        for v, b in right.items():
            result[u ^ v] += a*b
    return result


def recombinations():
    n = 4
    scopes = [(0, 1, 2), (1, 2, 3)]
    half, copies = 24, 49
    cases = 0
    worst = Fraction(0)
    for forbidden in [(0, 0), (5, 2), (3, 7)]:
        m = len(scopes)
        steps = Counter(errors(x, scopes, forbidden) for x in range(1 << n))
        aug = Counter((x << m) | errors(x, scopes, forbidden) for x in range(1 << n))
        raw, joint = [Counter({0: 1})], [Counter({0: 1})]
        for _ in range(copies):
            raw.append(convolve(raw[-1], steps))
            joint.append(convolve(joint[-1], aug))
        def deviation(counts, q, t):
            return max(abs(Fraction(counts.get(s, 0) << q, 1 << (n*t))-1) for s in range(1 << q))
        epsilon = max(deviation(raw[half], m, half), deviation(joint[half], m+n, half))
        assert epsilon < Fraction(1, 4)
        limit = (1+epsilon)/(1-epsilon)
        for target in range(1 << m):
            for size in range(1, copies+1):
                for w in range(1 << n):
                    mass = sum(joint[size][(w << m) | e]*raw[copies-size][e ^ target] for e in range(1 << m))
                    ratio = Fraction(mass << n, raw[copies][target])
                    assert ratio <= limit and ratio >= 1/limit
                    worst = max(worst, abs(ratio-1))
                    cases += 1
    return cases, float(worst)


def walsh(values):
    values = list(values)
    width = 1
    while width < len(values):
        for start in range(0, len(values), 2*width):
            for i in range(start, start+width):
                a, b = values[i], values[i+width]
                values[i], values[i+width] = a+b, a-b
        width *= 2
    return values


def rank_one_checks():
    n, copies = 4, 63
    scopes = [(0, 1, 2), (1, 2, 3)]
    faces = features(scopes)
    M = len(faces)
    full = 1 << M
    face_pos = {face: i for i, face in enumerate(faces)}
    feature_steps = [0]*full
    for word in range(1 << n):
        feature_steps[monomials(word, faces)] += 1
    masses = [a//full for a in walsh([v**copies for v in walsh(feature_steps)])]
    total = (1 << n)**copies
    assert min(masses) > 0 and sum(masses) == total
    eps = max(abs(Fraction(a*full, total)-1) for a in masses)
    assert eps < Fraction(1, 4)
    pairs_mask = sum(1 << i for i, f in enumerate(faces) if f.bit_count() == 2)
    n_pairs = pairs_mask.bit_count()
    cases = 0
    for forbidden in product(range(8), repeat=2):
        raw_rows = []
        for scope, corner in zip(scopes, forbidden):
            # The indicator of row f is the product of x or (1+x) on each site.
            ones = sum(1 << v for j, v in enumerate(scope) if corner >> j & 1)
            sites = sum(1 << v for v in scope)
            linear = sum(1 << pos for face, pos in face_pos.items()
                         if face & sites == face and face & ones == ones)
            raw_rows.append((linear, int(ones == 0)))
        def passes(t):
            return all(parity(t & row) == constant for row, constant in raw_rows)
        fiber = [(t, mass) for t, mass in enumerate(masses) if passes(t)]
        assert len(fiber) == 1 << (n+n_pairs)
        assert all(passes(monomials(w, faces)) == (errors(w, scopes, forbidden) == 0)
                   for w in range(1 << n))
        conditioned_mass = sum(mass for _, mass in fiber)
        pairs = [(t, mass) for t, mass in fiber
                 if (t ^ monomials(t & 15, faces)) & pairs_mask == 0]
        rank_one = [(t, mass) for t, mass in pairs if t == monomials(t & 15, faces)]
        nsat = sum(errors(w, scopes, forbidden) == 0 for w in range(1 << n))
        assert len(pairs) == 1 << n and len(rank_one) == nsat
        ratio = Fraction(sum(mass for _, mass in rank_one)*len(fiber), conditioned_mass*nsat)
        assert (1-eps)/(1+eps) <= ratio <= (1+eps)/(1-eps)
        cases += len(pairs)
    return cases


if __name__ == '__main__':
    print('exact chart lifts and prescribed moments', deterministic_charts())
    print('pair-glued fibers and rank-one comparisons', rank_one_checks())
    print('good charts and total charts', mass_by_chart())
    print('replica parity comparisons and largest observed density deviation', recombinations())
