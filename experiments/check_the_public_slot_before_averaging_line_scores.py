"""Independent ordered line and threshold checks for the active-slot score."""

from collections import Counter
from fractions import Fraction as F
from itertools import product

from centered_rational_line_scores_for_a_public_pair import direct_list, score_tables
from majority_on_uniform_reached_regular_syndromes import Evaluation
from near_uniform_protected_syndromes_by_affine_sampling import Field


def check_threshold(row, bits):
    u = len(row)
    m = sum(bits)
    mu = sum(row, F(0))/u
    h = tuple((1+t-mu)/2 for t in row)
    assert min(h) >= 0 and max(h) <= 1
    grid = sorted(set(h) | {0, 1})
    signed = F(0)
    peak = F(0)
    for a, b in zip(grid, grid[1:]):
        value = F(sum((1-2*(z > a))*(1-2*bit) for z, bit in zip(h, bits)), u)
        peak = max(peak, abs(value))
        signed += value*(b-a)
    direct = sum((x-mu)*bit for x, bit in zip(row, bits))*2/u
    assert signed == direct and peak >= abs(direct)
    assert signed == sum((mu-x)*(1-2*bit) for x, bit in zip(row, bits))/u
    return signed


def test_lines():
    q = 4
    field = Field(q)
    points = list(product(range(q), repeat=3))
    m = 3

    def live(p):
        a, h, z = p
        return ((1 ^ a) & h).bit_count() % 2 and z != 1

    def scores(u, d):
        a, h, z = u
        x = ((1 ^ a) & h).bit_count() % 2
        return (int(d == (0, 0, 0)), 1, x, 1-x, int(z == 1), F((a+2*h+z) % 3, 2))
    rows = []
    for u, d in product(points, repeat=2):
        line = tuple(tuple(x ^ field.mul(i, y) for x, y in zip(u, d)) for i in range(m))
        rows.append((line, sum(map(live, line)), scores(u, d)))
    P = len(points)
    hits = Counter(c for _, c, _ in rows)
    assert hits == {0: 1576, 1: 1620, 2: 864, 3: 36}
    bits = [((1 ^ a) & h).bit_count() % 2 for a, h in product(range(q), repeat=2)]
    for i in range(6):
        den = sum(c for _, c, _ in rows)
        ordinary = F(sum(s[i] for _, _, s in rows), P*P)
        slot = F(sum(c*s[i] for _, c, s in rows), den)
        hit = F(sum(s[i] for _, c, s in rows if c), P*P-hits[0])
        table = score_tables(field, lambda u, d: scores(u, d)[i], 1, m)
        assert slot == F(sum(z for p, z in zip(points, table) if live(p)), sum(map(live, points)))
        assert ordinary == sum(table)/P
        if i == 0:
            assert slot == ordinary == F(1, 64) and hit == F(1, 140)
        if i == 1:
            assert ordinary == hit == slot == 1
        cor = [check_threshold(table[z::q], bits) for z in range(q)]
        assert slot-ordinary == (0, 0, F(5, 24), F(-5, 24), F(-1, 12), F(-29, 1152))[i]
        without_root_test = sum(x for j, x in enumerate(table) if bits[j//q])/(q*sum(bits))
        assert abs(slot-without_root_test) <= F(1, 4)
        assert F(3, 4)*(without_root_test-ordinary) == sum(cor)/q
        assert max(map(abs, cor)) >= F(3, 4)*abs(without_root_test-ordinary)
        print(i, ordinary, slot, hit, slot-ordinary, cor)


def relation(q):
    # P=1,1+X,1+X². The only rank losses occur on F4.
    counts = [(q-4)*q//8 for _ in range(8)]
    for s in (0, 7, 0, 1):
        counts[s] += q//2
    for s in (0, 3, 5, 6):
        counts[s] += q//2
    assert sum(counts) == q*q

    def roots(s):
        c0 = s.bit_count() % 2
        c1 = (s >> 1) & 1
        c2 = (s >> 2) & 1
        return (not c0)+(not (c0 ^ c1 ^ c2))+2*(c0 == c1 == c2) if s else q
    return counts, [roots(s) for s in range(8)]


def exactmix(q, r, m):
    counts, roots = relation(q)
    w = sum(c for s, c in enumerate(counts) if s % 2 != s//2 % 2)
    live = tagged = 0
    for s in range(1, 8):
        for b in range(1, 8):
            if b & s != s:
                continue
            sign = (-1)**((b ^ s).bit_count())
            a = sum(c for x, c in enumerate(counts) if x & b == b)
            d = sum(c for x, c in enumerate(counts) if x & b == b and x % 2 != x//2 % 2)
            p = sign*a**(r-1)*(q-roots[s])
            live += a*p
            tagged += d*p
    return (F(tagged, live)-F(w, q*q))/m


def scalar():
    q = 256
    code = Evaluation(q, Field(q).modulus, 4)
    rho = F(1, 16)
    v = (1, 0, 1, 0)
    word = code.encoding(v)
    assert [i for i, u in enumerate(code.evaluate(v)) if not u] == [1]
    assert 4*q*rho**2 == code.length
    for mass, alternating in [(16, False), (16, True), (15, True)]:
        nums = [(1-2*bit)*mass*(a != 1)*(-1 if alternating and a % 2 else 1)
                for a in range(q) for bit in word[q*a:q*(a+1)]]
        assert sum(nums) == 0
        vals = [F(1, 2)+F(x, q-1) for x in nums]
        got = direct_list(code, vals, rho)
        brute = {}
        for p in product((0, 1), repeat=code.length):
            sums = [sum(nums[i*q+h]*(1-2*((y & h).bit_count() % 2)) for h in range(q))
                    for i, y in enumerate(code.evaluate(p))]
            brute[p] = F(sum(map(abs, sums)), q*q*(q-1))
        assert got == tuple(p for p in brute if brute[p] >= rho)
        assert got == ((v,) if mass == 16 else ())
        signed = check_threshold(vals, word)
        assert abs(signed) == (brute[v]/(q-1) if alternating else brute[v])
        print("q256", mass, alternating, signed, brute[v], got)
    assert direct_list(code, [F(3, 7)]*(q*q), rho) == ()
    try:
        direct_list(code, vals, rho-F(1, 10**9))
    except ValueError:
        pass
    else:
        raise AssertionError("field cutoff should reject this budget")


def prices():
    m = 649
    L = 2
    result = []
    for e in range(8, 19):
        q = 4**e
        delta = F(L-1, q)
        # Public first slot scores E(1+X), one root at one.
        g = F(q+1, 2*q*m)
        rho = F(63, 64)*(g-delta)/19
        assert F(q-m+1, q*q) < delta
        if rho > 0:
            result.append((e, q*rho*rho))
    direct = next(e for e, z in result if 4*z >= L)
    old = next(e for e, z in result if z >= 16*L)
    assert (direct, old) == (15, 18)
    print("first exponents", direct, old)


def three():
    m = 649
    for q in (4, 16, 64, 256):
        counts, roots = relation(q)
        f = Field(q)
        cols = [(1, 1 ^ a, 1 ^ f.mul(a, a)) for a in range(q)]
        histogram = Counter(sum(((y & h).bit_count() % 2) << i for i, y in enumerate(row))
                            for row in cols for h in range(q))
        assert counts == [histogram[i] for i in range(8)]
        for s in range(8):
            bad = sum((a*(s & 1) ^ b*((s >> 1) & 1) ^ c*((s >> 2) & 1)) == 0 for a, b, c in cols)
            assert bad == roots[s]
    for e in (34, 35, 37, 38):
        q = 4**e
        g = exactmix(q, 19, m)
        lower = F(489, 10**12)
        assert lower < g < F(490, 10**12)
        rho = F(63, 64)*(lower-F(2, q))/19
        assert (4*q*rho**2 >= 3) == (e >= 35)
        assert (q*rho**2 >= 48) == (e >= 38)
        assert rho > F(2, q)
        print("exact mixed", e, float(g), float(q*rho**2))


if __name__ == "__main__":
    test_lines()
    scalar()
    prices()
    three()
