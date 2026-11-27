"""Small deterministic BCH, concatenated decoding and majority-chart witness controls."""

from itertools import combinations, product
from math import comb

from folded_literal_advice import field_product


class Field:
    def __init__(self, modulus):
        self.degree = modulus.bit_length() - 1
        self.q = 1 << self.degree
        self.table = [[field_product(a, b, modulus) for b in range(self.q)] for a in range(self.q)]
        self.inverse = [0] + [row.index(1) for row in self.table[1:]]

    def mul(self, a, b):
        return self.table[a][b]

    def power(self, a, e):
        out = 1
        while e:
            if e & 1:
                out = self.mul(out, a)
            e >>= 1
            a = self.mul(a, a)
        return out

    def evaluate(self, p, x):
        val = 0
        for c in reversed(p):
            val = self.mul(val, x) ^ c
        return val

    def solve(self, matrix, rhs, unique=False):
        width = len(matrix[0])
        rows = [list(row) + [v] for row, v in zip(matrix, rhs)]
        pivots = []
        for j in range(width):
            pos = len(pivots)
            pivot = next((i for i in range(pos, len(rows)) if rows[i][j]), None)
            if pivot is None:
                continue
            rows[pivot], rows[pos] = rows[pos], rows[pivot]
            inv = self.inverse[rows[pos][j]]
            rows[pos] = [self.mul(inv, x) for x in rows[pos]]
            for i, row in enumerate(rows):
                if i != pos and row[j]:
                    rows[i] = [x ^ self.mul(row[j], y) for x, y in zip(row, rows[pos])]
            pivots.append(j)
        if any(row[-1] and not any(row[:-1]) for row in rows) or (unique and len(pivots) != width):
            return None
        result = [0] * width
        for row, j in zip(rows, pivots):
            result[j] = row[-1]
        return result

    def div(self, p, d):
        rem = trim(p)
        quot = [0] * max(0, 1 + len(p) - len(d))
        while len(rem) >= len(d):
            i = len(rem) - len(d)
            v = self.mul(rem[-1], self.inverse[d[-1]])
            quot[i] = v
            for j, c in enumerate(d):
                rem[i + j] ^= self.mul(c, v)
            rem = trim(rem)
        return trim(quot), rem

    def gcd(self, p, d):
        while d:
            p, d = d, self.div(p, d)[1]
        return [self.mul(v, self.inverse[p[-1]]) for v in p]

    def square(self, p, modulus):
        out = [0] * (2 * len(p))
        for i, v in enumerate(p):
            out[2 * i] = self.mul(v, v)
        return self.div(out, modulus)[1]

    def roots(self, polynomial):
        y = [0, 1]
        power = y
        for _ in range(self.degree):
            power = self.square(power, polynomial)
        if self.div(poly_add(power, y), polynomial)[1]:
            return None
        factors = [polynomial]
        for i in range(self.degree):
            pieces = []
            for factor in factors:
                tr, v = [], [0, 1 << i]
                for _ in range(self.degree):
                    tr = poly_add(tr, v)
                    v = self.square(v, factor)
                left = self.gcd(factor, tr)
                right, rem = self.div(factor, left)
                assert not rem
                pieces.extend(p for p in [left, right] if len(p) > 1)
            factors = pieces
        assert all(len(p) == 2 and p[1] == 1 for p in factors)
        return [p[0] for p in factors]


def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def poly_add(p, q):
    return trim([(p[i] if i < len(p) else 0) ^ (q[i] if i < len(q) else 0)
                 for i in range(max(len(p), len(q)))])


def vector_sum(values):
    out = 0
    for value in values:
        out ^= value
    return out


def tag(field, t):
    return 1 | sum(field.power(t, d) << (1 + j * field.degree) for j, d in enumerate((1, 3, 5, 7)))


def tags_from_sum(field, packed):
    s = [0] * 9
    for j, d in enumerate((1, 3, 5, 7)):
        s[d] = (packed >> (1 + j * field.degree)) & (field.q - 1)
    for d in (2, 4, 6, 8):
        s[d] = field.mul(s[d // 2], s[d // 2])
    roots = []
    for h in range(4, 0, -1):
        hankel = [[s[a+b+1] for b in range(h)] for a in range(h)]
        cs = field.solve(hankel, s[h+1:2*h+1], unique=True)
        if cs is not None:
            roots = field.roots(cs + [1])
            if roots is None or 0 in roots:
                return None
            break
    if (len(roots) ^ packed) & 1:
        roots.append(0)
    if len(roots) > 4 or vector_sum(tag(field, t) for t in roots) != packed:
        return None
    return sorted(roots)


class Protection:
    def __init__(self, payload):
        self.payload = payload
        self.f = Field(0b100101)
        b, q = self.f.degree, self.f.q
        self.s = (payload + b - 1) // b
        self.outer = 4 * self.s
        assert self.outer <= q
        self.inner = 24 * b
        self.length = self.outer * self.inner
        distance = self.inner // 4
        weights = [0] * q
        generator = []
        for index in range(self.inner):
            remaining = self.inner - 1 - index
            tails = [sum(comb(remaining, i) for i in range(min(threshold, remaining + 1)))
                     for threshold in range(distance + 1)]
            def score(col):
                return sum(tails[max(0, distance - weights[u] - ((u & col).bit_count() & 1))]
                           for u in range(1, q))
            col = min(range(q), key=score)
            generator.append(col)
            for u in range(1, q):
                weights[u] += (u & col).bit_count() & 1
        assert min(weights[1:]) >= distance
        self.words = [sum(((u & col).bit_count() % 2) << i for i, col in enumerate(generator))
                      for u in range(q)]

    def encode(self, payload):
        b = self.f.degree
        coefs = [(payload >> (b * i)) & (self.f.q - 1) for i in range(self.s)]
        return sum(self.words[self.f.evaluate(coefs, x)] << (self.inner * x)
                   for x in range(self.outer))

    def decode(self, word):
        ys = []
        mask = (1 << self.inner) - 1
        for i in range(self.outer):
            chunk = (word >> (self.inner * i)) & mask
            ys.append(min(range(self.f.q), key=lambda j: (chunk ^ self.words[j]).bit_count()))
        e = (self.outer - self.s) // 2
        equations, rhs = [], []
        for x, y in enumerate(ys):
            powers = [self.f.power(x, j) for j in range(self.s + e)]
            equations.append(powers[:self.s + e] + [self.f.mul(y, v) for v in powers[:e]])
            rhs.append(self.f.mul(y, powers[e]))
        answer = self.f.solve(equations, rhs)
        if answer is None:
            return None
        polynomial, rem = self.f.div(answer[:self.s + e], answer[self.s + e:] + [1])
        if rem or len(polynomial) > self.s:
            return None
        payload = sum(v << (self.f.degree * j) for j, v in enumerate(polynomial))
        if payload.bit_length() > self.payload or (word ^ self.encode(payload)).bit_count() > self.length // 32:
            return None
        return payload


def generator_control():
    # Translate this implication domain away from zero before finding its generators.
    domain = [r ^ 6 for r in range(16) if
              (not (r & 3) or (r & 4)) and (not (r & 4) or (r & 8))]
    base = domain[-1]
    rows = sorted(r ^ base for r in domain)
    generators = {0}
    for i in range(4):
        containing = [r for r in rows if r >> i & 1]
        if containing:
            result = 15
            for r in containing:
                result &= r
            generators.add(result)
    assert generators <= set(rows)
    quads = [quad for quad in combinations(rows, 4) if vector_sum(quad) == 0]
    other = sorted(set(rows) - generators)
    for bits in range(1 << len(other)):
        active = {r for j, r in enumerate(other) if bits >> j & 1}
        if all(len(active.intersection(quad)) % 2 == 0 for quad in quads):
            assert not active
    return len(rows), len(generators)


def sketch_control(field):
    code = Protection(4 * field.degree + 1)
    labels = [0, 1, 2, 7]
    honest = [code.encode(tag(field, t)) for t in labels]
    # Deliberately corrupt one outer symbol of the four-way XOR into a different exact inner word.
    delta = min(code.words[1:], key=int.bit_count)
    positions = [i for i in range(code.inner) if delta >> i & 1]
    perturb = [sum(1 << i for i in positions[j::4]) for j in range(4)]
    assert max(x.bit_count() for x in perturb) <= code.length // 128
    noisy = [a ^ b for a, b in zip(honest, perturb)]
    base, a0, a1, mode = noisy[0], noisy[0] ^ noisy[1], noisy[0] ^ noisy[2], vector_sum(noisy)
    assert code.decode(mode) == vector_sum(tag(field, t) for t in labels)
    def recover(affine, column):
        decoded_generators = set()
        for g in (0, 1, 2):
            center = affine[0] ^ (affine[1] if g & 1 else 0) ^ (affine[2] if g & 2 else 0)
            for y in (center, center ^ column):
                payload = code.decode(y)
                roots = tags_from_sum(field, payload) if payload is not None else None
                if roots is not None and len(roots) == 1:
                    decoded_generators.update(roots)
        full = set(decoded_generators)
        for y in (0, column):
            payload = code.decode(y)
            roots = tags_from_sum(field, payload) if payload is not None else None
            if roots is not None:
                full.update(roots)
        return decoded_generators, full
    singles, all_labels = recover((base, a0, a1), mode)
    assert singles == {0, 1, 2} and all_labels == set(labels)
    # Proper pin packets select the hidden fourth label on the four old bit coordinates.
    true = 7
    old = []
    for i in range(4):
        sites = (i, (i+1) % 4, (i+2) % 4)
        for row in product(range(2), repeat=3):
            if row[0] != (true >> i & 1):
                old.append(tuple(-(j + 1) if v else j + 1 for j, v in zip(sites, row)))
    def passes(word):
        return all(any((word >> (abs(l)-1) & 1) == (l > 0) for l in c) for c in old)
    assert [t for t in all_labels if passes(t)] == [true]
    # Majority must occur after the four additions. Distribute mixed copy errors across rows.
    reps = 5
    repeated_delta = [1, 1 << code.length, 1 << (2 * code.length), 0]
    assert max(v.bit_count() for v in repeated_delta) <= 5 * code.length // 1024
    repeated = [sum(v << (code.length * j) for j in range(reps)) ^ err
                for v, err in zip(honest, repeated_delta)]
    def collapse(word):
        return sum((sum((word >> (i + code.length * j)) & 1 for j in range(reps)) > reps // 2) << i
                   for i in range(code.length))
    collapsed = collapse(vector_sum(repeated))
    assert [collapse(v) for v in repeated] == honest
    assert collapsed != vector_sum(honest)
    assert code.decode(collapsed) == vector_sum(tag(field, t) for t in labels)
    return code.length, len(positions), sorted(all_labels)


if __name__ == "__main__":
    f = Field(0b10011)
    count = 0
    for size in range(5):
        for labels in combinations(range(f.q), size):
            assert tags_from_sum(f, vector_sum(tag(f, t) for t in labels)) == list(labels)
            count += 1
    print("Verified distinct-label subsets, translated domain/generators", count, generator_control())
    print("Protected length, targeted inner flips and decoded chart labels", sketch_control(f))
