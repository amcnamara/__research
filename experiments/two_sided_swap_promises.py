"""Finite checks for two-sided affine crossing promises, using Python integers."""
from itertools import product
from math import isqrt
from random import Random


def span(basis):
    values = [0]
    for v in basis:
        values += [w ^ v for w in values]
    return values


def basis(values):
    pivots = {}
    for v in sorted(values):
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
    return list(pivots.values())


def flats(n):
    result = {frozenset({0})}
    for length in range(n):
        layer = [s for s in result if len(s) == 1 << length]
        for s in layer:
            for v in range(1 << n):
                if v not in s:
                    result.add(s | {x ^ v for x in s})
    return sorted({frozenset(x ^ offset for x in s)
                   for s in result for offset in range(1 << n)}, key=lambda s: tuple(sorted(s)))


def coordinates(vectors, private, project):
    other = list(basis(private))
    private_dim = len(other)
    labels = []
    for p, q in vectors:
        if project(p, q) not in span(other):
            labels.append((p, q))
            other.append(project(p, q))
    words = span(other)
    coordinates = {value: (i >> private_dim, i % (1 << private_dim))
                   for i, value in enumerate(words)}
    return labels, coordinates, private_dim


def test_affine(r, t, width):
    e = r & t
    if not e:
        return 0
    mask = (1 << width) - 1
    x0, y0 = min(e) >> width, min(e) & mask
    origin = (x0 << width) | y0
    ep = sorted(((p ^ origin) >> width, (p ^ origin) & mask) for p in e)
    p0 = [x for x, y in ep if not y]
    q0 = [y for x, y in ep if not x]
    labels, left, a = coordinates(ep, p0, lambda x, y: x)
    labs, right, b = coordinates(labels, q0, lambda x, y: y)
    assert labs == labels
    h = len(labels)
    assert len(e) == 1 << (a + b + h)

    def chart(pair):
        x, y = (pair >> width) ^ x0, (pair & mask) ^ y0
        if x in left and y in right:
            return left[x], right[y]
        return None

    def diff(s):
        return {p ^ q for item in s if (z := chart(item)) for (p, _), (q, _) in [z]}

    dr, dt = diff(r), diff(t)
    assert dr & dt == {0}
    for s, skews in [(r, dr), (t, dt)]:
        for p, (j, _) in left.items():
            for q, (k, _) in right.items():
                pair = ((p ^ x0) << width) | (q ^ y0)
                assert (pair in s) == (j ^ k in skews)
    for p, q in product(r, t):
        cp, cq = chart(p), chart(q)
        keep = False
        if cp and cq:
            (i, a0), (j, b0) = cp
            (ip, ap), (jp, bp) = cq
            keep = i == jp and j == ip and a0 == ap and b0 == bp
        assert keep == (p == q)
    return len(r) * len(t)


def shell_parameters(g):
    ell = max(1, isqrt(g))
    dim = (g + ell - 1) // ell
    bound = (1 << ell) - 1
    radius = dim * bound**2
    bounds = [bound] * dim
    remainder = radius
    while remainder > 16:
        bounds.append(isqrt(remainder))
        remainder = 2 * isqrt(remainder)
    return ell, dim, radius, bounds + [1] * remainder, remainder


def shell(word, g):
    ell, dim, radius, bounds, ones = shell_parameters(g)
    digits = [(word >> (i * ell)) % (1 << ell) for i in range(dim)]
    remainder = radius - sum(x*x for x in digits)
    for _ in range(dim, len(bounds) - ones):
        x = isqrt(remainder)
        digits.append(x)
        remainder -= x*x
    assert remainder <= ones
    digits += [1] * remainder + [0] * (ones - remainder)
    assert sum(x*x for x in digits) == radius
    assert all(0 <= x <= b for x, b in zip(digits, bounds))
    return tuple(digits)


def mixed_radix(value, moduli):
    result = []
    for m in moduli:
        value, digit = divmod(value, m)
        result.append(digit)
    assert not value
    return tuple(result)


def edges(centers, directions, moduli):
    return [[(tuple((x-y) % m for x, y, m in zip(z, a, moduli)),
              tuple((x+y) % m for x, y, m in zip(z, a, moduli))) for a in directions]
            for z in centers]


def test_induced(matchings):
    graph = {e for matching in matchings for e in matching}
    assert len(graph) == sum(map(len, matchings))
    entries = 0
    for matching in matchings:
        for i, (x, _) in enumerate(matching):
            for j, (_, y) in enumerate(matching):
                assert ((x, y) in graph) == (i == j)
                entries += 1
    return entries


def test_product(m0, m1):
    # Opposite one-sided freedoms. The first symbol is (block, index).
    # Observe the exact same four-leg tensor in both factorizations.
    def codes(q):
        i, j = q
        return m0[i//2][i%2], m1[j//2][j%2]

    words = list(product(range(4), repeat=2))
    codeset = {q: codes(q) for q in words}
    r = [(x, y) for x, y in product(words, repeat=2) if x[0]//2 == y[0]//2 and x[1] == y[1]]
    t = [(x, y) for x, y in product(words, repeat=2) if x[0] == y[0] and x[1]//2 == y[1]//2]
    for (x, y), (u, v) in product(r, t):
        f = all(c[0] == d[0] for c, d in zip(codeset[x], codeset[v]))
        g = all(c[1] == d[1] for c, d in zip(codeset[y], codeset[u]))
        assert (f and g) == (x == u and y == v)
    return len(r) * len(t)


def elimination(rows):
    """An independent row image and the coordinate relations among all input rows."""
    pivots, relations = {}, []
    for i, row in enumerate(rows):
        coords = 1 << i
        while row:
            j = row.bit_length()
            if j not in pivots:
                pivots[j] = row, coords
                break
            v, c = pivots[j]
            row ^= v
            coords ^= c
        if not row:
            relations.append(coords)
    return pivots, relations


def local_tables(blocks):
    result = []
    for rows, allowed in blocks:
        result.append([sum((-1)**((mask & word).bit_count() % 2) for word in allowed)
                       for mask in range(1 << len(rows))])
    return result


def evaluate_character(tables, mask):
    result = 1
    for table in tables:
        result *= table[mask % len(table)]
        mask //= len(table)
    assert not mask
    return result


def common_coordinates(l, r):
    left = [v for rows, _ in l for v in rows]
    right = [v for rows, _ in r for v in rows]
    assert not elimination(left)[1] and not elimination(right)[1]
    _, rels = elimination(left + right)
    return left, right, rels


def convolve(n, l, r):
    left, right, rels = common_coordinates(l, r)
    ts, us = local_tables(l), local_tables(r)
    size = 1 << len(left)
    numerator = 0
    for v in span(rels):
        numerator += evaluate_character(ts, v % size) * evaluate_character(us, v // size)
    numerator <<= n
    denominator = size << len(right)
    assert numerator % denominator == 0
    return numerator // denominator, 1 << len(rels)


def witness_syndromes(blocks, checks):
    previous = {0: 0}
    offset = 0
    for rows, allowed in blocks:
        layer = {}
        for local in allowed:
            words = local << offset
            diff = sum((((c & words).bit_count() % 2) << j) for j, c in enumerate(checks))
            for syndrome, partial in previous.items():
                layer.setdefault(syndrome ^ diff, partial | words)
        offset += len(rows)
        previous = layer
    return previous


def lift(n, rows, values):
    augmented = [r | (((values >> j) & 1) << n) for j, r in enumerate(rows)]
    pivots = {}
    for item in augmented:
        while (v := item % (1 << n)):
            j = v.bit_length()-1
            if j not in pivots:
                pivots[j] = item
                break
            item ^= pivots[j]
        assert v or not item
    w = 0
    for j, row in sorted(pivots.items()):
        w |= (((row >> n) ^ ((row & w).bit_count() & 1)) << j)
    return w


def witness(n, l, r):
    lr, rr, checks = common_coordinates(l, r)
    d = len(lr)
    ls = witness_syndromes(l, [c % (1 << d) for c in checks])
    rs = witness_syndromes(r, [c >> d for c in checks])
    both = ls.keys() & rs.keys()
    if not both:
        return None
    syndrome = next(iter(both))
    w = lift(n, lr+rr, ls[syndrome] | (rs[syndrome] << d))
    assert side_value(w, l) and side_value(w, r)
    return w


def side_value(w, blocks):
    return all(sum(((v & w).bit_count() % 2) << j for j, v in enumerate(rows)) in allowed
               for rows, allowed in blocks)


def test_residuals(rng):
    comparisons = 0
    for n in range(3, 9):
        def random_side():
            rows = []
            while len(rows) < n:
                v = rng.randrange(1, 1 << n)
                if v not in span(rows):
                    rows.append(v)
            blocks = []
            i = 0
            while i < n and rng.randrange(6):
                d = min(rng.randrange(1, 4), n-i)
                blocks.append((rows[i:i+d], set(j for j in range(1 << d) if rng.randrange(2))))
                i += d
            return blocks

        for _ in range(40):
            l, r = random_side(), random_side()
            total = sum(side_value(w, l) and side_value(w, r) for w in range(1 << n))
            assert convolve(n, l, r)[0] == total
            assert (witness(n, l, r) is not None) == bool(total)
            comparisons += 1
    # A binary pin reads the common bit; 11 pins are ordinary AND outputs fixed to 1.
    controls = []
    for lp, rp, left in [(0, 1, {3}), (1, 1, {3}), (1, 1, {0, 1, 2})]:
        l = [([1], {lp}), ([2, 4], left)]
        r = [([1], {rp}), ([8, 16], {3})]
        controls.append(convolve(5, l, r))
    assert controls == [(0, 2), (1, 2), (3, 2)]
    return comparisons, controls


def guarded_projection(phi, m):
    # Explicit projected support on two (m+2)-bit boundary words.
    wordbits = m+2
    words = range(1 << wordbits)
    pairs = list(product(words, repeat=2))
    r = {(x, y) for x, y in pairs if not ((x ^ y) & 1) and
         (not ((x ^ y) >> 2) or any(phi))}
    t = {(x, y) for x, y in pairs if not ((x ^ y) & 2)}
    e = r & t
    a = sum(x == 0 for x, y in e)
    b = sum(y == 0 for x, y in e)
    assert all(any(v == x for v, _ in s) and any(w == x for _, w in s)
               for x in words for s in (r, t))
    return a*b


def scope_tables(clauses):
    scopes = {}
    for clause in clauses:
        variables = tuple(sorted(abs(lit) for lit in clause))
        # The assignment falsifying the clause sets precisely its negative literals.
        bad = sum(((-v in clause) << i) for i, v in enumerate(variables))
        scopes.setdefault(variables, set(range(1 << len(variables)))).discard(bad)
    return scopes


def test_cnf_controls():
    def equality(u, v):
        return [(-u, v), (u, -v)]

    def and_gate(u, v, z):
        return [(-u, -v, z), (u, -z), (v, -z)]

    native = []
    for left_pin, right_pin, output in [(0, 1, 1), (1, 1, 1), (1, 1, 0)]:
        # Identify the two crossing wires before literal enumeration.
        # First and second pairs use port variables 1..5 and 6..10.
        clauses = []
        for i in (1, 2):
            clauses.extend(equality(i, 5+i))
        for i in (3, 4, 5):
            clauses.extend(equality(i, 5+i))
        clauses.extend(and_gate(2, 3, 11))
        clauses.extend(and_gate(9, 10, 12))
        clauses += [(1 if left_pin else -1,), (6 if right_pin else -6,),
                    (11 if output else -11,), (12,)]
        # The standard three AND clauses have different scopes. Recognize the
        # gate as a macro on its three-variable scope before grouping leftovers.
        used = set()
        found = []
        clause_set = {frozenset(c) for c in clauses}
        for ternary in (c for c in clauses if len(c) == 3):
            positive = [v for v in ternary if v > 0]
            negative = [abs(v) for v in ternary if v < 0]
            if len(positive) == 1 and len(negative) == 2:
                z, (u, v) = positive[0], negative
                macro = [frozenset(c) for c in and_gate(u, v, z)]
                if set(macro) <= clause_set:
                    used.update(macro)
                    found.append((u, v, z))
        assert found == [(2, 3, 11), (9, 10, 12)]
        tables = scope_tables([c for c in clauses if frozenset(c) not in used])
        assert all(tables[i, i+5] == {0, 3} for i in range(1, 6))
        l = [([1], tables[1,]), ([2, 4], {3} if tables[11,] == {1} else {0, 1, 2})]
        r = [([1], tables[6,]), ([8, 16], {3})]
        total = sum(all(any(bool(word & (1 << (abs(v)-1))) == (v > 0) for v in clause)
                        for clause in clauses) for word in range(1 << 12))
        assert convolve(5, l, r)[0] == total
        native.append(total)
    return native


def main():
    rng = Random(1066)
    little = flats(2)
    cases = [(r, t, 1) for r, t in product(little, repeat=2)]
    more = flats(4)
    cases += [(rng.choice(more), rng.choice(more), 2) for _ in range(1500)]
    entries = sum(test_affine(*case) for case in cases)
    count = 0
    for g in range(1, 6):
        bounds = shell_parameters(g)[3]
        moduli = [2*b + 1 for b in bounds]
        directions = [shell(q, g) for q in range(1 << g)]
        centers = [mixed_radix(q, moduli) for q in range(1 << g)]
        count += test_induced(edges(centers, directions, moduli))
    for g in (12, 32, 128, 512, 2048):
        for _ in range(12):
            shell(rng.getrandbits(g), g)
    compact = edges(list(product(range(3), repeat=2))[:8],
                    list(product(range(2), repeat=2)), [3, 3])
    assert test_induced(compact) == 128
    left = {x for row in compact for x, _ in row}
    right = {y for row in compact for _, y in row}
    assert len(left) * len(right) == 81
    two = edges([(0,), (1,)], [(0,), (1,)], [3])
    joint = test_product(two, two)
    residuals, controls = test_residuals(rng)
    native = test_cnf_controls()
    assert native == [0, 1, 3]
    costs = [guarded_projection(phi, 3) for phi in ([False]*4, [False, True], [True]*4)]
    assert costs == [1, 64, 64]
    print(f"affine pairs {len(cases)}, nonempty promised entries {entries}; "
          f"shell induced boxes {count}; compact ranks (1,81) vs linear (1,128); "
          f"two-slack entries {joint}; native counts {native}; residual comparisons {residuals}, "
          f"(count, characters) {controls}; guarded crossed ranks {costs}")


if __name__ == "__main__":
    main()
