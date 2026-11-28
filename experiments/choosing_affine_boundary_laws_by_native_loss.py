"""Exact affine-face controls and independent checks on the nine-triple region."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, log2, sqrt
from random import Random


def span(rows):
    out = {0}
    for row in rows:
        out.update(x ^ row for x in list(out))
    return out


def parity(mask, word):
    return (mask & word).bit_count() % 2


def exact_seed(frequencies, n):
    remaining = set(frequencies) - {0}
    generators = []
    while remaining:
        word = 0
        for i in range(n):
            decided = [u for u in remaining if u.bit_length() <= i+1]
            trial = word | (1 << i)
            if sum(parity(u, trial) for u in decided) > sum(parity(u, word) for u in decided):
                word = trial
        hit = {u for u in remaining if parity(u, word)}
        assert 2*len(hit) >= len(remaining)
        remaining -= hit
        generators.append(word)
    return sorted(span(generators))


def check_marginals():
    rng = Random(63001)
    comparisons = 0
    for n in range(3, 10):
        for _ in range(8):
            maps = [rng.sample(range(1, 1 << n), rng.randint(1, 3)) for _ in range(6)]
            frequencies = set().union(*(span(rows) for rows in maps)) - {0}
            points = exact_seed(frequencies, n)
            assert len(points) <= 2*(len(frequencies)+1)
            for rows in maps:
                def label(x):
                    return tuple(parity(u, x) for u in rows)
                small = Counter(map(label, points))
                full = Counter(map(label, range(1 << n)))
                assert full.keys() == small.keys()
                assert all(full[v]*len(points) == small[v]*(1 << n) for v in full)
                comparisons += 1
    return comparisons


def best_from_spectrum(spectrum, budget):
    best, choices = 0, set()
    for size in range(1, budget+1):
        for generators in combinations(spectrum, size):
            words = [0]
            for row in generators:
                words.extend([w ^ row for w in words])
            if len(set(words)) != len(words):
                continue
            for signs in range(1 << size):
                diff = sum((-1)**parity(i, signs) * spectrum.get(w, 0)
                           for i, w in enumerate(words) if w)
                if diff <= best:
                    if diff < best:
                        choices.clear()
                        best = diff
                    choices.add(tuple(sorted((w, parity(i, signs)) for i, w in enumerate(words) if w)))
    return best, choices


def compare_all_faces():
    rng = Random(119)
    tests = 0
    for n in range(2, 6):
        for _ in range(6):
            support = rng.sample(range(1, 1 << n), min(6, (1 << n)-1))
            score = {u: rng.choice([-5, -2, 1, 3]) for u in support}
            cube = [sum((-1)**parity(u, x)*c for u, c in score.items()) for x in range(1 << n)]
            exact = 0
            for normals in combinations(range(1, 1 << n), 2):
                costs = [0]*4
                for x, value in enumerate(cube):
                    costs[parity(normals[0], x)+2*parity(normals[1], x)] += value
                exact = min(exact, Fraction(min(costs), 1 << (n-2)))
            best, _ = best_from_spectrum(score, 2)
            assert best == exact
            tests += 1
    return tests


def rows_on(sites):
    return [row for row in combinations(sites, 3) if row != tuple(sites[:3])]


def check_traps():
    cases = []
    for budget, q, modules in [(1, 2, 3), (2, 4, 4)]:
        rows, heavy = [], []
        serial = 0
        outgoing = None
        for _ in range(modules):
            d, e = serial, serial+1
            serial += 2
            heavy.append((1 << d) ^ (1 << e))
            for j in range(q):
                a = outgoing if j == 0 and outgoing is not None else serial
                serial += a == serial
                b, c = serial, serial+1
                serial += 2
                rows.extend(rows_on([a,b,c,d,e]))
                if j == q-1:
                    outgoing = b
        coeffs = Counter((1 << i) ^ (1 << j) for row in rows for i, j in combinations(row, 2))
        survivors = set(heavy)
        for _ in range(modules // budget):
            value, outcomes = best_from_spectrum(coeffs, budget)
            assert value == -3*q*budget and len(outcomes) == comb(len(survivors), budget)
            for outcome in outcomes:
                fixed = {u for u, bit in outcome if u in survivors and bit}
                assert len(fixed) == budget
            fixed = sorted(fixed)
            # Substitute E=1+D in the actual remaining pair characters.
            for mask in fixed:
                survivors.remove(mask)
                high = 1 << (mask.bit_length()-1)
                updated = Counter()
                for u, weight in coeffs.items():
                    key = u ^ mask if u & high else u
                    if key:
                        updated[key] += -weight if u & high else weight
                coeffs = {u: c for u, c in updated.items() if c}
        cases.append((budget, q, len(rows), q*modules))
    rows = rows_on(list(range(5)))
    def fails(x, row):
        return len({(x >> i) & 1 for i in row}) == 1
    counts = [sum(fails(x, row) for row in rows) for x in range(32)]
    assert counts.count(0) == 2
    assert min(v for x, v in enumerate(counts) if parity(24, x)) == 1
    return cases


def check_residuals():
    # Independently form physical comparison configurations and orbit the full
    # label cube; no decoder or phase convention enters this integer partition.
    rows = rows_on(list(range(5)))
    code = []
    for x in range(16):  # Pin the fifth original spin.
        word = 0
        for a, b, c in rows:
            word = (word << 2) | (parity((1 << a) ^ (1 << b), x) << 1) | parity((1 << b) ^ (1 << c), x)
        code.append(word)
    assert len(set(code)) == 16
    allowed = {sum(d << (2*j) for j, d in enumerate(ds)) for ds in product(range(1, 4), repeat=9)}
    unused = set(range(1 << 18))
    histogram = Counter()
    while unused:
        leader = unused.pop()
        orbit = {leader ^ z for z in code}
        unused.difference_update(orbit)
        histogram[len(orbit & allowed)] += 1
    assert [histogram[i] for i in range(6)] == [4276, 6095, 4630, 1216, 155, 12]
    deficit = 3*histogram[3]*(1-sqrt(8/9))/(2*3**9)
    a, b = 1/512, deficit
    threshold = 128*(a*log2(a/b)+(1-a)*log2((1-a)/(1-b)))
    assert 0.259 < threshold < 0.260
    return histogram[3], threshold


if __name__ == "__main__":
    print("Threshold marginals and exhaustive best affine-face comparisons:", check_marginals(), compare_all_faces())
    print("Lookahead, copies per pair, total rows, forced loss:", check_traps())
    print("Three-word Fourier sectors and phase-control exponent:", *check_residuals())
