"""Check shared signs, a one-bit interpolation matrix and stopping at a verifier.

Python 3.11 or newer. No external packages. Miniature address laws only.
"""
from collections import Counter
from fractions import Fraction as R
from itertools import product
from random import Random

from majority_on_uniform_reached_regular_syndromes import Evaluation
from near_uniform_protected_syndromes_by_affine_sampling import Field
from recovering_nonzero_coefficients_from_unanchored_binary_scores import supports
from check_single_phase_chain_readout import moments, evaluations


F = range(4)
M = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def eval4(z, u):
    # P_{1+2u} = z + u_0 z^3 + u_1 z^5.
    return z ^ ((u & 1) * int(z != 0)) ^ ((u >> 1)*M[z][z])


def mask(z, h, r=1):
    return sum((((h & M[eval4(z, u)][r]).bit_count()) % 2) << u for u in F)


def signs(hist):
    return [R(sum((-1)**((v & k).bit_count())*count for v, count in hist.items()), sum(hist.values())) for k in range(16)]


def all_signs():
    front = Counter((mask(a, h), mask(a ^ b, h ^ c)) for a, b, h, c in product(F, repeat=4))
    back = Counter((mask(a, h), mask(a ^ b, h, r)) for a, b, h, r in product(F, repeat=4))
    # Change only the shared xi. Keep the final form and both points common.
    rival = Counter()
    for a, b, h in product(F, repeat=3):
        choices = [[mask(a ^ b, h, r) & (1 << u) for r in F] for u in F]
        for v in product(*choices):
            rival[mask(a, h), sum(v)] += 1

    def combined(last):
        hist = Counter()
        for (x, y), visits in front.items():
            for (z, w), count in last.items():
                hist[(x & z) ^ (y & w)] += visits*count
        return hist
    hist = combined(back)
    others = combined(rival)
    assert sum(hist.values()) == 4**8 and sum(others.values()) == 4**11
    actual = signs(hist)
    assert actual == list(moments(4, evaluations(4, 7)).values())
    broken = signs(others)
    assert all(actual[1 << i] == broken[1 << i] for i in F)
    assert actual[15] == R(141, 256) != broken[15]
    for i in F:
        v = 1 << i
        active = (1-actual[v])/2
        # Direct conditioning, then the product identity.
        delta = R(sum(count*(-1)**((z & (15 ^ v)).bit_count())
                  for z, count in hist.items() if z & v), active*4**8)-actual[15 ^ v]
        assert 2*active*delta == actual[v]*actual[15 ^ v]-actual[15]
        if i == 3:
            assert (active, delta) == (R(55, 2048), -R(12987, 11264))
        print("target", 1+2*i, "active", active, "other three change", delta)
    print("shared/rehashed product", actual[15], broken[15])
    return hist


def ideal():
    # One slot, d=2. Every linear form on the labels has eight choices.
    masks = [sum((((1+2*u) & r).bit_count() % 2) << u for u in F) for r in range(8)]
    one = signs(Counter(x & y for x, y in product(masks, repeat=2)))
    assert all(one[k] == R(1, 2)**k.bit_count() for k in range(15)) and one[15] == R(1, 4)
    for d, m in ((2, 2), (20, 649)):
        p = R(1, 2**d)
        mu = (1-2*p)**m
        tau = ((1-2*p)**4+16*(p**3-p**4))**m
        effect = (mu**4-tau)/(1-mu)
        if d == 2:
            assert effect == -R(5, 64)
        else:
            assert R(7, 10**12) < -effect < R(8, 10**12)
        print("ideal d,m", d, m, "active", float((1-mu)/2), "change", float(effect))


def measured(code, step, draw):
    """One bit per nonzero slope and form. No active slots or labels."""
    q, mul = code.q, code.mul
    width = q.bit_length()-1
    grid = [[0]*q for _ in range(q)]
    for b in range(1, q):
        c = 1
        for _ in range(step-1):
            c = mul[b][c]
        row = grid[mul[b][c]]
        images = [mul[c][1 << j] for j in range(width)]
        for h in range(q):
            # h dot (c*z) = g dot z with g = multiplication(c)^T h.
            g = sum(((h & y).bit_count() & 1) << j for j, y in enumerate(images))
            assert not row[g]
            row[g] = 1-2*draw(b, h)
        assert 0 not in row
    return grid


def trial(code, d, slots, threshold, bit, verify, rng):
    """An ordinary trial. bit consumes d consecutive tuples of four symbols.

    Front rows are (point, mask, slope, mask slope). Last is
    (point, slope, hash, mask). binary coordinates have low bit first.
    """
    q = code.q
    i = rng.getrandbits((d-1).bit_length())
    if i >= d:
        return None
    data = [tuple(rng.getrandbits(q.bit_length()-1) for _ in range(4)) for _ in range(d)]
    alpha, aux = data[i][:2]

    def draw(b, h):
        a = code.mul[b][alpha]
        data[i] = (a, h, b, aux) if i < d-1 else (a, b, aux, h)
        return bit(tuple(data))
    grid = measured(code, 1 << (slots-1).bit_length(), draw)
    for v in supports(code, grid, threshold, range(code.length)):
        if v[0] and verify(v[1:]):
            return v[1:]
    return None


def planted():
    q = 256
    code = Evaluation(q, Field(q).modulus, 2)
    mul = code.mul

    def value(z):
        return z ^ mul[z][mul[z][z]]
    rng = Random(4401)
    for seed in range(3):
        calls = 0

        def bit(addr):
            nonlocal calls
            calls += 1
            (a, h, b, k), (z, t, xi, u) = addr
            first = (value(a) & h).bit_count() & (value(z) & u).bit_count()
            second = (value(a ^ b) & (h ^ k)).bit_count() & (mul[xi][value(z ^ t)] & u).bit_count()
            return ((first ^ second) & 1) ^ int(rng.getrandbits(4) == 0)
        check = trial(code, 2, 2, R(4, 5), bit, lambda w: w == (1,), Random(seed))
        print("sampled trial", seed, "calls", calls, "result", check)
        assert calls == q*(q-1) and check == ((1,) if not seed else None)


def matrix(last):
    rng = Random(78411+int(last))
    q = 256
    code = Evaluation(q, Field(q).modulus, 2)
    mul = code.mul

    def value(v):
        return v ^ mul[v][mul[v][v]]

    def scalar(a, h):
        return (a & h).bit_count() & 1
    # Both slots survive on fixed row, identical nonzero symbol.
    assert scalar(value(2), 2) == 1

    def signal(a, b, xi, h):
        first, second = value(a), value(a ^ b)
        if last:
            return scalar(first, h) ^ scalar(mul[xi][second], h)
        return scalar(first, h) ^ scalar(second, h ^ xi)

    def ordinary():
        a, h, b, k, z, t, xi, u = (rng.randrange(q) for _ in range(8))
        return ((scalar(value(a), h) & scalar(value(z), u)) ^
                (scalar(value(a ^ b), h ^ k) & scalar(mul[xi][value(z ^ t)], u)))

    def noise():
        return int(rng.randrange(16) == 0)
    centered = 0
    signs = 0
    count = 0
    roots = []

    def draw(b, h):
        nonlocal centered, signs, count
        x = mul[2][b]
        a = value(x)
        c = value(x ^ b)
        source = signal(x, b, 2 if last else 7, h)
        phase = 0 if last else scalar(c, 7)
        G = a ^ (mul[2][c] if last else c)
        assert scalar(G, h) ^ phase == source
        sample = source ^ noise()
        rival = ordinary() ^ noise()
        centered += (1-2*source)*(rival-sample)
        signs += (1-2*source)*(1-2*sample)
        count += 1
        if not h and not G:
            roots.append(b)
        return sample
    grid = measured(code, 2, draw)
    A = 2 ^ (mul[2][3] if last else 3)
    B = mul[2][4] ^ (mul[2][mul[3][mul[3][3]]] if last else mul[3][mul[3][3]])
    assert A and B and len(roots) == 1 and count == q*(q-1)
    score = sum(abs(sum((1-2*scalar(A ^ mul[t][B], g))*s for g,
                s in enumerate(row))) for t, row in enumerate(grid))
    assert score >= signs > q*q*R(4, 5) and centered > q*q*R(2, 5)
    result = tuple(supports(code, grid, R(4, 5), range(2)))
    assert result == ((1, 1),)
    assert not tuple(supports(code, [[0]*q]*q, R(4, 5), range(2)))
    print("last", last, "zero", roots, "two-bit", centered,
          "one-bit", signs, "absolute", score, "over", q*q, result)


def stopped(hist):
    # Formula with one known accepting word 11. Only that state and the
    # rejecting state 00 carry mass. Reflection in the initial state follows
    # each verification. Both comparison circuits use the same detector.
    active = R(sum(n for z, n in hist.items() if z & 8), sum(hist.values()))

    def test(t, epsilon):
        difference = success = R(0)
        for inside, weight in ((1, active), (0, 1-active)):
            f = inside/active-1
            u = epsilon*abs(f)
            a, b = (1-u*u)/(1+u*u), 2*u/(1+u*u)
            # Detector picks one of the two Hadamard outcomes from the
            # published fixed formula. No active-address sampler.

            def score(x, y):
                return (x+(y if inside else -y))**2/2

            def reflection(x, y):
                twice = 2*(x*a+y*b)
                return twice*a-x, twice*b-y
            x, y = a, b
            for _ in range(t):
                assert reflection(a, b) == (a, b)
                x, y = reflection(x, -y)
                assert x*x+y*y == 1
            difference += weight*f*(score(x, y)-score(a, b))
            success += weight*b*b
        certified = active*difference**2/(4*t*t*(1-active))
        assert 0 < certified <= success
        return certified/success
    for t in (1, 3, 8):
        ratios = [test(t, R(1, 2**k)) for k in (12, 16, 20)]
        assert ratios[0] < ratios[1] < ratios[2] and ratios[-1] > R(99999, 100000)
        print("gates", t, "lower over actual", *[float(r) for r in ratios])


if __name__ == "__main__":
    histogram = all_signs()
    ideal()
    stopped(histogram)
    planted()
    for last_mode in (False, True):
        matrix(last_mode)
