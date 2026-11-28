"""Completion counts, bounded-occurrence compilation and algebraic list recovery."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random


def valid(row, word):
    a, b, c = [(word >> abs(v)) & 1 ^ (v < 0) for v in row]
    return a != b or b != c


def gate_rows(x, y, z, r):
    return [(x, y, -z), (x, r, -z), (y, r, -z)]


def split_uses(rows):
    """Make one site per occurrence and two private NAE checks for each link."""
    children = {}
    output = []
    counter = 0
    for row in rows:
        new = []
        for v in row:
            counter += 1
            children.setdefault(abs(v), []).append(counter)
            new.append(counter if v > 0 else -counter)
        output.append(tuple(new))
    links = []
    for copies in children.values():
        for a, b in zip(copies, copies[1:]):
            counter += 1
            links.append((a, b, counter))
            output.extend(((a, -b, counter), (a, -b, -counter)))
    return output, children, links


def counted(rows):
    """Exact variable elimination on the actual tiny printed clauses."""
    factors = []
    for row in rows:
        scope = tuple(sorted(map(abs, row)))
        assert len(set(scope)) == 3
        table = []
        for bits in range(8):
            word = sum(((bits >> j) & 1) << v for j, v in enumerate(scope))
            table.append(int(valid(row, word)))
        factors.append((scope, table))
    while any(scope for scope, _ in factors):
        neighborhoods = {}
        for scope, _ in factors:
            for v in scope:
                neighborhoods.setdefault(v, set()).update(scope)
        v = min(neighborhoods, key=lambda item: (len(neighborhoods[item]), item))
        chosen = [f for f in factors if v in f[0]]
        factors = [f for f in factors if v not in f[0]]
        union = sorted(neighborhoods[v] - {v}) + [v]
        positions = [[union.index(x) for x in scope] for scope, _ in chosen]
        table = [0] * (1 << (len(union) - 1))
        for mask in range(1 << len(union)):
            weight = 1
            for (_, values), indices in zip(chosen, positions):
                key = sum(((mask >> index) & 1) << i for i, index in enumerate(indices))
                weight *= values[key]
            table[mask % len(table)] += weight
        factors.append((tuple(union[:-1]), table))
    result = 1
    for _, (constant,) in factors:
        result *= constant
    return result


def local_compiler():
    # Physical sites r,x,y,z. External inputs vary independently in either gauge.
    r, x, y, z = 1, 2, 3, 4
    for sx, sy in product((-1, 1), repeat=2):
        rows = gate_rows(sx * x, sy * y, z, r)
        for value in range(16):
            word = value << 1
            relative = lambda site: ((word >> abs(site) ^ word >> r) & 1) ^ (site < 0)
            assert all(valid(row, word) for row in rows) == (relative(z) == (relative(sx * x) & relative(sy * y)))
    rows = gate_rows(x, y, z, r) + [(r, x, 5), (r, z, 6), (r, z, 7), (r, z, 8), (r, -z, 9)]
    # One x reward, two z rewards, a neutral z probe. Its two-site marker uses r,z.
    split, copies, links = split_uses(rows)
    times = Counter(abs(v) for row in split for v in row)
    assert max(times.values()) <= 5
    external = split[-1 - 2 * len(links)]  # second neutral row, literal -z
    marker = (external[0], -external[1], max(times) + 1)
    denominator = counted(split)
    numerator = counted(split + [marker])
    expected = sum(2 ** (a + 2 * (a & b)) for a, b in product(range(2), repeat=2))
    with_marker = sum((1 + (a & b)) * 2 ** (a + 2 * (a & b)) for a, b in product(range(2), repeat=2))
    assert denominator == expected * (1 << (len(links) + 2))
    assert Fraction(numerator, denominator) == Fraction(with_marker, expected)
    assert len(copies) == 9
    print(f"64 signed AND controls; exact count {denominator} after {len(links)} equality links; ratio {Fraction(numerator, denominator)}")


def failure(row, word):
    return not valid(row, word << 1)


def check_isolation():
    rng = Random(192247)
    # All four forbidden complement classes on one triple give a known optimum > 0.
    frustrated = [(1, a * 2, b * 3) for a, b in product((-1, 1), repeat=2)]
    sources = [frustrated, [(1, 2, 3)], [(1, 2, 3), (1, 2, -3)]]
    for _ in range(20):
        sources.append([tuple(v * rng.choice((-1, 1)) for v in rng.sample(range(1, 4), 3))
                        for _ in range(rng.randrange(1, 8))])
    isolated = all_trials = 0
    for rows in sources:
        losses = [sum(failure(row, y) for row in rows) for y in range(8)]
        optimum = min(losses)
        hits = 0
        for weights in product(range(1, 7), repeat=3):
            w = 1 + sum(weights)
            score = [w * (len(rows) - loss) + sum(v for i, v in enumerate(weights) if (y >> i) & 1)
                     for y, loss in enumerate(losses)]
            maximum = max(score)
            masses = [1 << (15 * s) for s in score]
            z = sum(masses)
            nonoptimal = sum(mass for loss, mass in zip(losses, masses) if loss != optimum)
            assert nonoptimal * 4096 <= z
            if score.count(maximum) == 1:
                y = score.index(maximum)
                assert losses[y] == optimum and (z - masses[y]) * 4096 <= z
                # A neutral marker then a single added reward give this exact fraction.
                for mask in range(8):
                    one = sum(mass for x, mass in enumerate(masses) if (x & mask).bit_count() % 2)
                    assert int(2 * one > z) == ((y & mask).bit_count() % 2)
                hits += 1
        assert hits >= 108
        isolated += hits
        all_trials += 216
    print(f"{all_trials} weight draws across {len(sources)} sources; {isolated} isolated optima and all trigger masses passed")


FIELD_SIZE = 16
MODULUS = 0b10011


def mul(x, y):
    value = 0
    while y:
        if y & 1:
            value ^= x
        y >>= 1
        x <<= 1
        if x >= FIELD_SIZE:
            x ^= MODULUS
    return value


def power(x, exponent):
    v = 1
    for _ in range(exponent):
        v = mul(v, x)
    return v


def field_value(coefficients, x):
    result = 0
    for value in reversed(coefficients):
        result = mul(result, x) ^ value
    return result


def nullvector(matrix, width):
    mat = [list(row) for row in matrix]
    pivots = []
    for j in range(width):
        row = next((i for i in range(len(pivots), len(mat)) if mat[i][j]), None)
        if row is None:
            continue
        p = len(pivots)
        mat[p], mat[row] = mat[row], mat[p]
        inv = power(mat[p][j], FIELD_SIZE - 2)
        mat[p] = [mul(v, inv) for v in mat[p]]
        for i in range(len(mat)):
            if i != p and mat[i][j]:
                scale = mat[i][j]
                mat[i] = [a ^ mul(scale, b) for a, b in zip(mat[i], mat[p])]
        pivots.append(j)
    free = next(j for j in range(width) if j not in pivots)
    solution = [0] * width
    solution[free] = 1
    for row, j in enumerate(pivots):
        solution[j] = mat[row][free]
    return solution


def children(poly):
    """One root-prefix step for a bivariate polynomial over GF(16)."""
    minimum = min(i for (i, _), a in poly.items() if a)
    poly = {(i - minimum, j): a for (i, j), a in poly.items() if a}
    degree = max(j for _, j in poly)
    constant = [poly.get((0, j), 0) for j in range(degree + 1)]
    for b in range(FIELD_SIZE):
        if field_value(constant, b):
            continue
        child = {}
        for (i, j), a in poly.items():
            for l in range(j + 1):
                if l & ~j:  # binomial(j,l) is even
                    continue
                term = (i + l, l)
                child[term] = child.get(term, 0) ^ mul(a, power(b, j - l))
        yield b, {ij: a for ij, a in child.items() if a}


def roots(poly, k):
    found = []
    def visit(q, prefix):
        if len(prefix) == k:
            found.append(tuple(prefix))
            return
        for b, child in children(q):
            visit(child, prefix + [b])
    visit(poly, [])
    return found


def list_control():
    rng = Random(1095)
    tested = 0
    for _ in range(20):
        message = tuple(rng.randrange(FIELD_SIZE) for _ in range(2))
        rows = []
        for x in range(FIELD_SIZE):
            correct = field_value(message, x)
            received = [((correct & t).bit_count() & 1) for t in range(FIELD_SIZE)]
            for j in rng.sample(range(FIELD_SIZE), 3):
                received[j] ^= 1
            lists = []
            for a in range(FIELD_SIZE):
                agreement = sum(bit == ((a & t).bit_count() & 1) for t, bit in enumerate(received))
                if agreement >= 12:
                    lists.append(a)
            rows.append(lists)
        constraints = [(x, y) for x, symbols in enumerate(rows) for y in symbols]
        # This finite received word permits interpolation below the number of hits.
        degree = 0
        while (degree + 1) * (degree + 2) // 2 <= len(constraints):
            degree += 1
        assert degree < sum(field_value(message, x) in row for x, row in enumerate(rows))
        mons = [(i, j) for i in range(degree + 1) for j in range(degree + 1 - i)]
        mat = [[mul(power(x, i), power(y, j)) for i, j in mons] for x, y in constraints]
        q = {ij: v for ij, v in zip(mons, nullvector(mat, len(mons))) if v}
        assert message in roots(q, 2)
        # Square the polynomial. Characteristic-two multiplicities must survive.
        squared = {(2 * i, 2 * j): mul(a, a) for (i, j), a in q.items()}
        assert message in roots(squared, 2)
        tested += 1
    print(f"{tested} corrupted GF(16) code panels decoded by interpolation, including repeated-root controls")


def prefix_control():
    rng = Random(2048)
    n = 6
    size = 1 << n
    word = 43
    sign = lambda v: (-1) ** (v.bit_count() & 1)
    # F(t) is a possible noisy predictor expectation, measured in units of 1/8.
    amplitudes = [rng.choice((2, 4, 6, 8)) * sign(t & word) for t in range(size)]
    for t in rng.sample(range(size), 13):
        amplitudes[t] *= -1
    fourier = [sum(a * sign(t & y) for t, a in enumerate(amplitudes)) for y in range(size)]
    assert fourier[word] > size
    count = 0
    for k in range(n + 1):
        prefixes = 1 << k
        suffixes = size // prefixes
        for a in range(prefixes):
            expected = sum(fourier[y]**2 for y in range(a, size, prefixes))
            # Explicit shared suffix and independent prefixes in the second moment.
            total = sum(sign(a & (u ^ v)) * amplitudes[j * prefixes + u] * amplitudes[j * prefixes + v]
                        for j in range(suffixes) for u in range(prefixes) for v in range(prefixes))
            assert expected == suffixes * total
            if a == word % prefixes:
                assert expected >= fourier[word]**2
            count += 1
    print(f"{count} exact shared-suffix mass identities for a stochastic noisy mask predictor")


def minimum_cut(capacity, source, sink):
    residual = [row[:] for row in capacity]
    while True:
        parent = {source: source}
        queue = [source]
        for u in queue:
            for v, cap in enumerate(residual[u]):
                if cap > 0 and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return set(parent)
        path = []
        node = sink
        while node != source:
            path.append((parent[node], node))
            node = parent[node]
        gain = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= gain
            residual[v][u] += gain


def switching_control():
    rng = Random(241)
    n = 6
    cases = 0
    for _ in range(32):
        rows = [tuple((j + 1) * rng.choice((-1, 1)) for j in rng.sample(range(n), 3))
                for _ in range(8)]
        coeff = Counter()
        for row in rows:
            for a, b in combinations(row, 2):
                coeff[tuple(sorted((abs(a) - 1, abs(b) - 1)))] += 1 if a * b > 0 else -1
        # Finite control enumerates the deletion and switch; the note gives FPT recognition.
        optimum = None
        for h in range(n + 1):
            for fixed in combinations(range(n), h):
                free = sorted(set(range(n)) - set(fixed))
                for g in range(1 << n):
                    z = lambda i: (g >> i) & 1
                    if not all(val * (-1)**(z(i) ^ z(j)) <= 0 for (i, j), val in coeff.items()
                               if i in free and j in free):
                        continue
                    optimum = fixed, free, g
                    break
                if optimum is not None:
                    break
            if optimum is not None:
                break
        fixed, free, gauge = optimum
        weights = [rng.randrange(1, 13) for _ in range(n)]
        w = 1 + sum(weights)
        def score(y):
            return sum(p * ((y >> i) & 1) for i, p in enumerate(weights)) - w * sum(failure(row, y) for row in rows)
        best = None
        for values in product((0, 1), repeat=len(fixed)):
            pins = dict(zip(fixed, values))
            g = lambda i: (gauge >> i) & 1
            costs = {i: [-4 * weights[i] * (g(i) ^ b) for b in (0, 1)] for i in free}
            cap = [[0] * (n + 2) for _ in range(n + 2)]
            for (i, j), val in coeff.items():
                if i in free and j in free:
                    cap[i][j] += 2 * w * abs(val)
                    cap[j][i] += 2 * w * abs(val)
                elif (i in pins) != (j in pins):
                    v, p = (j, i) if i in pins else (i, j)
                    for b in (0, 1):
                        costs[v][b] += w * val * (-1)**(b ^ g(v) ^ pins[p])
            for i in free:
                c0, c1 = costs[i]
                cap[n][i] = c1 - min(c0, c1)
                cap[i][n + 1] = c0 - min(c0, c1)
            shore = minimum_cut(cap, n, n + 1)
            bits = dict(pins)
            bits.update({i: g(i) ^ (i not in shore) for i in free})
            value = score(sum(bit << i for i, bit in bits.items()))
            best = value if best is None else max(best, value)
        assert best == max(score(y) for y in range(1 << n))
        cases += 1
    print(f"{cases} switched residual minimum-cut optimizations checked against all old words")


if __name__ == "__main__":
    local_compiler()
    check_isolation()
    list_control()
    prefix_control()
    switching_control()
