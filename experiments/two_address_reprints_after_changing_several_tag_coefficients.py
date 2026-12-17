"""Exact score correlations on a signed old source with bit tags.

This reduced arithmetic test does not materialize the outer power walk.
See reprinting_one_affine_chain_in_the_signed_power_test.py for literal
whole-walk checks of the one-guess mask that implements either sign.
"""
from fractions import Fraction as F
from itertools import product
from random import Random

from quantum_source_fingerprint import character, fwht
from weak_literal_advice import Field, interpolate, polynomial_roots


field = Field(19)
q, k = field.q, 3
assert q == 16
points = range(q)
e = (1, 1, 0, 1)
assert all(field.evaluate(e, a) for a in points)


def unpack(y, length):
    return tuple((y >> (4*i)) & 15 for i in range(length))


def proper(rows, x):
    return all(any((x >> (abs(t)-1)) & 1 == (t > 0) for t in row)
               for row in rows)


def raw_source(word):
    # Every triple has exactly one missing forbidden pattern.
    rows = []
    for i in range(0, 4*k, 3):
        for g in range(8):
            if g != word >> i & 7:
                rows.append(tuple((-1 if g >> j & 1 else 1)*(i+j+1)
                                  for j in range(3)))
    Random(815).shuffle(rows)
    return rows


def direct(rows):
    tables = {}
    for row in rows:
        order = tuple(map(abs, row))
        v = sum((t < 0) << j for j, t in enumerate(row))
        tables.setdefault(order, set()).add(v)
    result = 0
    for order, forbidden in tables.items():
        allow, = set(range(8))-forbidden
        for i, pos in enumerate(order):
            result |= (allow >> i & 1) << (pos-1)
    assert proper(rows, result)
    return result


def code(word):
    # Output coordinate (a,t) has bit index 16*a+t.
    return sum((character(t, v) < 0) << (q*a+t)
               for a, v in enumerate(word) for t in points)


def evaluation(x):
    return tuple(field.evaluate(unpack(x, k), a) for a in points)


def signed_extension(rows, word):
    out = rows.copy()
    u = 4*k
    reg = word
    constants = (u+1, u+2, u+3)
    for g in range(1, 8):
        out.append(tuple((-1 if g >> j & 1 else 1)*t
                         for j, t in enumerate(constants)))
    end = u+3

    def join(v, w):
        nonlocal end, reg
        end += 1
        assert 1 <= v < end and 1 <= w < end and v != w
        for i, j in product(range(2), repeat=2):
            out.append(((1-2*i)*v, (1-2*j)*w, (2*(i ^ j)-1)*end))
        reg |= (((reg >> (v-1)) ^ (reg >> (w-1))) & 1) << (end-1)
        return end

    # Compile the binary linear forms on three packed coefficients.
    forms = [code(evaluation(1 << i)) for i in range(u)]
    tags = []
    for pos in range(q*q):
        acc = constants[0]
        for j, form in enumerate(forms):
            if form >> pos & 1:
                acc = join(acc, j+1)
        tags.append(join(acc, constants[1]))
    assert proper(out, reg) and len(set(tags)) == q*q
    assert sum(((reg >> (v-1)) & 1) << j for j, v in enumerate(tags)) == code(evaluation(word))
    return end, len(out)


def error(h, a):
    # A whole affine polynomial times the fixed root-free cubic.
    return field.table[field.evaluate(e, a)][field.evaluate(unpack(h, 2), a)]


def maps():
    return ([((1 << q)-1) << (q*a) for a in points] +
            [code([error(1 << j, a) for a in points]) for j in range(8)])


def image(matrix, x):
    return sum((character(row, x) < 0) << j for j, row in enumerate(matrix))


def right_inverse(matrix):
    basis = {}
    for j in range(q*q):
        v, x = image(matrix, 1 << j), 1 << j
        while v and v.bit_length() in basis:
            w, t = basis[v.bit_length()]
            v, x = v ^ w, x ^ t
        if v:
            basis[v.bit_length()] = v, x
    assert len(basis) == len(matrix) == 24

    def lift(v):
        x = 0
        while v:
            w, t = basis[v.bit_length()]
            v, x = v ^ w, x ^ t
        return x

    return lift


class Orientation:
    def __init__(self, selected):
        self.rows = maps()
        self.inverse = right_inverse(self.rows)
        # One corrupted bit in each row prevents any exact valid row.
        self.linear = code(evaluation(selected)) ^ sum(1 << (q*a) for a in points)
        # Precompute the exact autocorrelation data from the score itself.
        self.row = {}
        for a, delta in product(points, repeat=2):
            pairs = [((1 << t) ^ (1 << (t ^ delta))) << (q*a) for t in points]
            z, = set(image(self.rows, p) for p in pairs)
            self.row[a, delta] = z, sum(character(self.linear, p) for p in pairs)

    def sign(self, x):
        z = image(self.rows, x)
        return character(self.linear, x) * character(z & 4095, z >> 12)

    def test_pair(self, x, shift):
        def value(p):
            return self.sign(p) * self.sign(p ^ shift)
        z = image(self.rows, shift)
        if z:
            # One fixed involution pairs the positive and negative summands.
            transpose = ((z & 4095) << 12) | (z >> 12)
            w = self.inverse(transpose & -transpose)
            assert value(x ^ w) == -value(x)
            return 0
        assert value(x) == character(self.linear, shift)
        return value(x)

    def table(self, positions):
        # Exact sum over all base measurement coefficients and all pairs
        # of masks at each requested point. No chosen witness or symbols.
        entries = []
        for z in range(q**len(positions)):
            y, s = 0, 1
            for a, d in zip(positions, unpack(z, len(positions))):
                v, t = self.row[a, d]
                y ^= v
                s *= t
            entries.append(0 if y else s)
        out = fwht(entries)
        assert min(out) >= 0 and sum(out) == q**(2*len(positions))
        return out

def verified_list(rows, oracle):
    # At two anchor symbols guess every ordered pair, without the raw law.
    counts = oracle((0, 1))
    tabs = [oracle((0, 1, a)) for a in points]
    accepted = []
    seen = set()
    for b, count in enumerate(counts):
        assert count == q**2
        scale = count*q**2
        soft = [[tab[b+q*q*y] for y in points] for tab in tabs]
        assert all(sum(row) == scale for row in soft)
        # Small exact test, choose a scale by direct interpolation.
        mult = [{y: 3*v//scale for y, v in enumerate(row) if 3*v >= scale}
                for row in soft]
        degree, poly = interpolate(mult, k, field)
        for coeff in polynomial_roots(poly, k, field):
            if sum(row.get(field.evaluate(coeff, a), 0)
                   for a, row in enumerate(mult)) <= degree:
                continue
            value = sum(c << (4*i) for i, c in enumerate(coeff))
            seen.add(value)
            if proper(rows, value):
                accepted.append((b, value))
    return accepted, seen


def compare_bases(response, actual):
    # Paired derivative at the true and opposite first-bit trials.
    tag = code(evaluation(actual))
    rng = Random(17)
    cleared = 0
    for shift_width in (1, 2, 3):
        for _ in range(160):
            x = rng.getrandbits(q*q)
            z, public = 0, []
            for _ in range(shift_width):
                a, t, u = [rng.randrange(q) for _ in range(3)]
                z ^= ((1 << t) ^ (1 << u)) << (q*a)
                public.append((a, t, u))
            assert z.bit_count() <= 2*shift_width
            if response.test_pair(x, z):
                cleared += 1
            trial = lambda p: character(tag, p) * response.sign(p)
            assert (trial(x)*trial(x ^ z) ==
                    character(tag, z) * response.sign(x) * response.sign(x ^ z))
    for a, b in product(points, repeat=2):
        tab = response.table((a, b))
        if a != b:
            assert set(tab) == {q*q}
        else:
            assert len(set(tab)) == 2
    assert 0 < cleared < 480
    return cleared


def moments(actual, selected):
    # Independent census by spectral law. The 2^16 independent row signs
    # disappear in every squared Walsh weight. The other 256 masks remain.
    f, g = evaluation(actual), evaluation(selected)
    lo, gain = F(4, q*q), F(q-4, q)
    agreements = []
    for h in range(q*q):
        hits = sum(a == b ^ error(h, j) for j, (a, b) in enumerate(zip(f, g)))
        agreements.append(lo + gain*hits/q)
    real = [sum(x**r for x in agreements) / len(agreements) for r in (1, 2, 3)]
    # For each h, subtracting its degree<3 interpolant on the distinct
    # sampled points permutes all q^3 raw messages by Vandermonde.
    def control(x):
        return lo + gain*evaluation(x).count(0)/q
    fake = [sum(control(x)**r for x in range(q**3)) / q**3 for r in (1, 2, 3)]
    assert real[:2] == fake[:2]
    if actual == selected:
        assert real[2]-fake[2] == gain**3 * F((q-1)*(q-2), q*q) * F(q-1, q**3)
    return real, fake


def triple_check(response, actual, selected):
    # Compare the direct two-reprint table against the other computation
    # of the third moment at the true symbols, including repeated points.
    f, g = evaluation(actual), evaluation(selected)
    hits = [[196 if u == v ^ error(h, j) else 4
             for j, (u, v) in enumerate(zip(f, g))] for h in range(q*q)]
    for a in points:
        y = f[0] + q*f[1] + q*q*f[a]
        assert q*q*response.table((0, 1, a))[y] == sum(b[0]*b[1]*b[a] for b in hits)


def matched_negative():
    # A line has two independent symbols. Never fake three as independent.
    words = [evaluation(h) for h in range(q*q)]
    assert len({(y[0], y[1]) for y in words}) == q*q
    hits = sum(y[0] == y[1] == y[2] == 0 for y in words)
    assert F(hits, q*q) == F(1, q*q) > F(1, q**3)
    def char(a, t):
        return (1 << (q*a + t))
    # Actual value at 2 = 3*f(0)+2*f(1) over this binary field.
    dual = lambda u: sum((character(1, field.table[u][1 << i]) < 0) << i
                         for i in range(4))
    joint = char(0, dual(3)) ^ char(1, dual(2)) ^ char(2, 1)
    assert {character(code(y), joint) for y in words} == {1}
    assert all(sum(character(code(y), joint ^ bit) for y in words) == 0
               for bit in [char(0, dual(3)), char(1, dual(2)), char(2, 1)])
    print('coherent line', F(hits, q*q), 'independent-site fake', F(1, q**3))


def binary_anchors(response, word):
    # Neither mask of an anchor is zero (the one corrupted location).
    ds = [((1 << 15) ^ (1 << (15 ^ (1 << i)))) << (q*a)
          for a in [0, 1] for i in range(4)]
    shifts, images, signs = [], [], []
    for d in ds:
        images.append(image(response.rows, d))
        signs.append(character(response.linear, d))
    for b in range(256):
        u, z, s = 0, 0, 1
        for i in range(len(ds)):
            if b >> i & 1:
                u ^= ds[i]
                z ^= images[i]
                s *= signs[i]
        assert u.bit_count() <= 16
        shifts.append((z, s))
    # Only the zero subset survives without an additional symbol test.
    assert len({z for z, s in shifts}) == 256
    shift = dict(shifts)
    assert shift[0] == 1
    points_at = evaluation(word)
    true_b = points_at[0] + q*points_at[1]
    for a in points:
        # Rows of the transform indexed by one subset and a mask difference.
        terms = [0]*(256*q)
        for v in points:
            z, s = response.row[a, v]
            match, = (j for j, (value, _) in enumerate(shifts) if value == z)
            terms[match*q+v] = shift[z]*s
        posterior = fwht(terms)
        for b in range(256):
            lo, hi = b*q, b*q+q
            weights = posterior[lo:hi]
            assert sum(weights) == q*q and set(weights) == {4, (q-2)**2}
            if b == true_b:
                assert weights[points_at[a]] == (q-2)**2
    print('binary anchors', true_b, 'prior', F(1, 256), 'posterior', F(196, 256))


def prime_control():
    # Packed digits with only eight legal values per prime symbol.
    # A common raw redraw can be denser than a uniform prime-field word.
    p, w = 11, 16
    def ev(c, a):
        return sum(t * a**j for j, t in enumerate(c)) % p
    packed = tuple(product(range(8), repeat=3))
    from collections import Counter
    for positions in ((0,), (0, 1), (3, 6, 9), (4, 4, 1)):
        full = Counter(tuple(ev(c, a) for a in positions) for c in packed)
        assert max(full.values()) <= 8**(3-len(set(positions)))
    # Padding the binary representation leaves five invalid symbols.
    selected = (6, 2, 7)
    lists = []
    for a in range(p):
        t = ev(selected, a)
        signs = [character(v, t) * (-1 if v == 0 else 1) for v in range(w)]
        prob = [F(z*z, w*w) for z in fwht(signs)]
        assert sum(prob) == 1 and sum(prob[p:]) == F(5, 64)
        lists.append(prob[:p])
    # Independent draws, redirect invalid symbols into zero.
    prob = []
    for a, weights in enumerate(lists):
        y = ev(selected, a)
        prob.append(weights[y] + (1-sum(weights) if y == 0 else 0))
    joint = [F(1)]
    for u in prob:
        joint = [v*(1-u)+z*u for v, z in zip(joint+[0], [0]+joint)]
    assert sum(joint) == 1 and sum(joint[7:]) > F(9, 10)
    print('prime field', p, 'invalid mass per row', 1-sum(lists[0]),
          'rounded success at seven matches', float(sum(joint[7:])))


def check():
    matched_negative()
    prime_control()
    for word in (0xB57, 0x4A8):
        rows = raw_source(word)
        selected = direct(rows)
        assert selected == word
        print('proper old extension', word, signed_extension(rows, word))
        response = Orientation(selected)
        triple_check(response, word, selected)
        binary_anchors(response, word)
        print('cancelled pairs', 480-compare_bases(response, word))
        ans, raw = verified_list(rows, response.table)
        assert len(ans) == 1 and ans[0][1] == word
        assert len(raw) == 1
        print('full anchors', ans, 'scores', *moments(word, selected))
        fixed = Orientation(selected ^ 1)
        triple_check(fixed, word, selected ^ 1)
        ans, raw = verified_list(rows, fixed.table)
        assert not ans and raw == {selected ^ 1}
        print('wrong orientation', ans, *moments(word, selected ^ 1))


if __name__ == '__main__':
    check()
