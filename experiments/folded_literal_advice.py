"""Exact single-formula folded-symbol recovery from a common literal-margin mixture."""

from itertools import product


def field_product(x, y, modulus):
    out = 0
    top = 1 << (modulus.bit_length() - 1)
    while y:
        if y & 1:
            out ^= x
        y >>= 1
        x <<= 1
        if x & top:
            x ^= modulus
    return out


def small(x, y):
    return field_product(x, y, 0b1011)


def extension(x, y):
    # F_8[T]/(T^2+T+1); Tr_{8/2}(1)=1.
    a, b = x & 7, x >> 3
    c, d = y & 7, y >> 3
    bd = small(b, d)
    return (small(a, c) ^ bd) | ((small(a, d) ^ small(b, c) ^ bd) << 3)


def field_power(x, exponent, multiply):
    result = 1
    while exponent:
        if exponent & 1:
            result = multiply(result, x)
        x = multiply(x, x)
        exponent >>= 1
    return result


def inner_signs(value):
    def mul(x, y):
        return field_product(x, y, 0b1000011)

    def trace(x):
        result = 0
        for _ in range(6):
            result ^= x
            x = mul(x, x)
        assert result in (0, 1)
        return result

    return tuple(1 - 2 * trace(mul(value, z)) for z in range(1, 64))


def symbol(message, point):
    def evaluate(f):
        return (f & 7) ^ small(point, f >> 3)
    return evaluate(message) | (evaluate(extension(message, message)) << 3)


class Formula:
    def __init__(self):
        self.word = []
        self.clauses = []

    def site(self, value):
        self.word.append(bool(value))
        return len(self.word)

    def equal(self, left, right):
        pad = self.site(False)
        self.clauses.extend((a, b, z) for a, b in ((-left, right), (left, -right)) for z in (pad, -pad))

    def xor(self, left, right):
        out = self.site(self.word[left - 1] != self.word[right - 1])
        for a, b, c in product((0, 1), repeat=3):
            if a ^ b ^ c:
                self.clauses.append(tuple(-i if v else i for i, v in zip((left, right, out), (a, b, c))))
        return out

    def make_critical(self):
        for i, value in enumerate(tuple(self.word), 1):
            j, k = self.site(value), self.site(value)
            for row in product((0, 1), repeat=3):
                if len(set(row)) == 2:
                    self.clauses.append(tuple(-a if v else a for a, v in zip((i, j, k), row)))


def compile_probes(message, codes):
    f = Formula()
    sites = [f.site(message >> i & 1) for i in range(6)]
    f.clauses.append(tuple(sites[:3]))  # An actual proper old clause.
    one = f.site(True)
    fillers = [f.site(False) for _ in range(2)]
    f.clauses.extend((one, a * fillers[0], b * fillers[1]) for a, b in product((-1, 1), repeat=2))
    # Relay all uses of each input through a bounded-fanout chain of copies.
    last = sites + [one]
    result = []
    for x in range(8):
        group = []
        for z in range(63):
            indices = [i for i in range(6) if codes[symbol(1 << i, x)][z] == -1]
            values = []
            for i in [6] + indices:  # The probe bit is 1 XOR the corresponding trace bit.
                old = last[i]
                last[i] = f.site(f.word[old - 1])
                f.equal(last[i], old)
                values.append(last[i])
            current = values[0]
            for v in values[1:]:
                current = f.xor(current, v)
            probe = f.site(f.word[current - 1])
            f.equal(probe, current)
            group.append(probe)
        result.append(group)
    f.make_critical()
    counts = [0] * len(f.word)
    critical = set()
    for clause in f.clauses:
        assert len(set(map(abs, clause))) == 3
        true = [l for l in clause if f.word[abs(l) - 1] == (l > 0)]
        assert true
        if len(true) == 1:
            critical.add(abs(true[0]))
        for l in clause:
            counts[abs(l) - 1] += 1
    assert len(critical) == len(f.word) and max(counts) <= 20
    return f, result


def null_vector(matrix):
    rows = [list(row) for row in matrix]
    width = len(rows[0])
    pivots = []
    for j in range(width):
        pos = len(pivots)
        k = next((k for k in range(pos, len(rows)) if rows[k][j]), None)
        if k is None:
            continue
        rows[pos], rows[k] = rows[k], rows[pos]
        inv = field_power(rows[pos][j], 6, small)
        rows[pos] = [small(inv, a) for a in rows[pos]]
        for k, row in enumerate(rows):
            if k != pos and row[j]:
                rows[k] = [x ^ small(row[j], y) for x, y in zip(row, rows[pos])]
        pivots.append(j)
    free = next(i for i in range(width) if i not in pivots)
    v = [0] * width
    v[free] = 1
    for row, j in zip(rows, pivots):
        v[j] = row[free]
    return v


def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def poly_add(p, q):
    return trim([(p[i] if i < len(p) else 0) ^ (q[i] if i < len(q) else 0)
                 for i in range(max(len(p), len(q)))])


def poly_div(p, q, multiply=extension, field_size=64):
    p, q = trim(p), trim(q)
    quotient = [0] * max(0, 1 + len(p) - len(q))
    inv = field_power(q[-1], field_size - 2, multiply)
    while len(p) >= len(q):
        i = len(p) - len(q)
        a = multiply(inv, p[-1])
        quotient[i] = a
        for j, b in enumerate(q):
            p[i + j] ^= multiply(a, b)
        p = trim(p)
    return trim(quotient), p


def poly_gcd(p, q):
    while q:
        p, q = q, poly_div(p, q)[1]
    inv = field_power(p[-1], 62, extension)
    return [extension(x, inv) for x in p]


def square_mod(p, modulus):
    out = [0] * (2 * len(p))
    for i, x in enumerate(p):
        out[2 * i] = extension(x, x)
    return poly_div(out, modulus)[1]


def field_roots(polynomial):
    y = [0, 1]
    v = y
    for _ in range(6):
        v = square_mod(v, polynomial)
    factors = [poly_gcd(polynomial, poly_add(y, v))]
    for i in range(6):
        next_factors = []
        for f in factors:
            tr, a = [], [0, 1 << i]
            for _ in range(6):
                tr = poly_add(tr, a)
                a = square_mod(a, f)
            g = poly_gcd(f, tr)
            for piece in (g, poly_div(f, g)[0]):
                if len(piece) > 1:
                    next_factors.append(piece)
        factors = next_factors
    assert all(len(f) == 2 and f[1] == 1 for f in factors)
    return [f[0] for f in factors]


def recover(lists):
    monomials = list(product(range(6), range(2), range(2)))
    matrix = []
    for x, keep in enumerate(lists):
        for v in keep:
            y, z = v & 7, v >> 3
            matrix.append([small(field_power(x, a, small), small(field_power(y, b, small), field_power(z, c, small)))
                           for a, b, c in monomials])
    coefs = null_vector(matrix)
    polys = [[0] * 6 for _ in range(4)]
    for (a, b, c), coef in zip(monomials, coefs):
        polys[b + 2 * c][a] ^= coef
    while True:
        parts = [poly_div(p, [1, 1, 1], small, 8) for p in polys]
        if any(rem for _, rem in parts):
            break
        polys = [quot for quot, _ in parts]
    residue = [sum(v << (3 * i) for i, v in enumerate(rem)) for _, rem in parts]
    return field_roots(trim(residue))


def run():
    codes = [inner_signs(i) for i in range(64)]
    true_message, other_message = 1 + 3 * 8, 3 * 8
    formula, probe_sites = compile_probes(true_message, codes)
    experts = [[2 * int(v) - 1 for v in formula.word] for _ in range(3)]
    lists, best_experts = [], set()
    for x, sites in enumerate(probe_sites):
        good, alt = symbol(true_message, x), symbol(other_message, x)
        assert good != alt
        j = x % 3
        for site, h, a in zip(sites, codes[good], codes[alt]):
            assert experts[j][site - 1] == h
            experts[(j + 1) % 3][site - 1] = a
            experts[(j + 2) % 3][site - 1] = -a
        words = [[row[i - 1] for i in sites] for row in experts]

        def corr(word, v):
            return sum(a * b for a, b in zip(word, codes[v]))

        assert [i for i, w in enumerate(words) if corr(w, good) >= 21] == [j]
        best_experts.add(j)
        keep = [v for v in range(64) if any(corr(w, v) >= 21 for w in words)]
        assert set(keep) == {good, alt}
        lists.append(keep)
    margins = [sum(row[i] for row in experts) for i in range(len(formula.word))]
    assert all((2 * int(v) - 1) * a >= 1 for v, a in zip(formula.word, margins))
    assert all(any((1 if l > 0 else -1) * margins[abs(l) - 1] >= 1 for l in clause)
               for clause in formula.clauses)
    assert len(best_experts) == 3
    decoded = [f for f in recover(lists) if all(symbol(f, x) in keep for x, keep in enumerate(lists))]
    assert set(decoded) == {true_message, other_message}
    assert [f for f in decoded if f & 7] == [true_message]
    return len(formula.word), len(formula.clauses), sorted(decoded)


def fixed_layout_mixture_control():
    # Two symbol bits, one local XOR gate, and one equality copy per block.
    def pattern(value):
        first, second = value & 1, value >> 1
        return (first, second, first ^ second, first)

    sites = [tuple(range(4)), tuple(range(4, 8)), (8,), (9,)]
    rows = [[pattern(value) for value in range(4)] for _ in range(2)]
    rows += [[(0,), (1,)] for _ in range(2)]
    pairs = []
    for support, patterns in zip(sites, rows):
        block_pairs = []
        for local_pattern in patterns:
            inside = dict(zip(support, local_pattern))
            block_pairs.append([
                tuple(2 * inside.get(j, outside) - 1 for j in range(10))
                for outside in (0, 1)
            ])
        pairs.append(block_pairs)
    checked = 0
    for selections in product(*(range(len(patterns)) for patterns in rows)):
        target = [2 * value - 1 for r, choice in zip(rows, selections) for value in r[choice]]
        experts = [word for block, choice in zip(pairs, selections) for word in block[choice]]
        assert len(experts) == 8
        assert [sum(column) for column in zip(*experts)] == [2 * sign for sign in target]
        checked += 1
    assert checked == 64 and sum(2 * len(block) for block in pairs) == 24
    return checked


if __name__ == '__main__':
    print('Critical sites, proper clauses and recovered messages:', run())
    print('Fixed-layout compatible targets checked:', fixed_layout_mixture_control())
