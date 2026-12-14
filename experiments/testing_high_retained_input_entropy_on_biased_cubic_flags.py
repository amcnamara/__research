"""Cubic tests on actual independent biased bits and dependent controls.

Unnormalized integer convolution weights test the decoupling exactly.
The conditional entropy diagnostics use logs. The large-parameter test
uses only rational upper bounds on the binary entropy.
"""
from collections import Counter
from fractions import Fraction
from math import exp, fsum, log, log1p, log2
from random import Random

from sidon_interfaces import multiply, rank
from testing_hamming_errors_in_the_second_cubic_coordinate_on_a_tree import (
    linear, powers, walsh,
)


def entropy(hist):
    n = sum(hist.values())
    return fsum(c*log2(n/c) for c in hist.values() if c)/n


def phase(a, x):
    return 1-2*((a & x).bit_count() & 1)


def basis(cols):
    b = []
    for x in cols:
        if rank(b+[x]) > len(b):
            b.append(x)
    return b


def image(cols, flag_counts, den):
    dist = Counter({0: 1})
    for c, k in zip(cols, flag_counts):
        new = Counter()
        for x, w in dist.items():
            if k < den:
                new[x] += (den-k)*w
            if k:
                new[x ^ c] += k*w
        dist = new
    assert sum(dist.values()) == den**len(cols)
    return dist


def bitlog(n, d):
    i = n.bit_length()-d.bit_length()
    assert n >= d
    return i+int(d << i < n)


def projection_test(labels, kept, cols, counts, cost, ell):
    """High unfiltered atom -> small span plus few active exceptions."""
    d = max([x.bit_length() for x in cols]+[0])
    total = sum(labels.values())
    top = max(labels.values())
    a = 1+bitlog(total, top)
    low = [v for v in range(1 << d)
           if sum(p for p, c in zip(counts, cols) if phase(v, c) == -1) <= 64*a]
    assert len(low)*2*total >= top << d
    good = [sum(phase(v, c) < 0 for v in low)*4 <= len(low) for c in cols]
    k = rank([x for x, g in zip(cols, good) if g])
    assert k <= 6*a
    assert sum(x for x, g in zip(counts, good) if not g) <= 4*a*64
    assert entropy(kept) <= ell*(1+cost+12*a)+1e-8
    # Also check the unrounded bound in the proof.
    assert entropy(kept) <= ell*(1+cost+12*(1+log2(total/top)))+1e-8


def control(b, seed):
    rng, q, cube = Random(seed), 1 << b, powers(b)
    m = 2*b+2
    cols = [1 << i | (rng.randrange(q) << b) for i in range(b)]
    cols += [rng.randrange(q*q) for _ in range(m-b)]
    loc = [v % q for v in cols]
    offset = rng.randrange(q*q)
    off, z0 = offset % q, offset >> b
    # Nonnegative character means on root bits, possibly zero or one.
    a = [rng.randrange(5) for _ in cols]
    a[:3] = [0, 4, 1]
    rates = [2*r*(8-r) for r in a]
    root = image(cols, a, 8)
    law = image(cols, rates, 64)
    size = 8**m
    # Complement some Bernoulli bits and shift the affine offset accordingly.
    switches = rng.randrange(1 << m)
    raw = [64-p if (switches >> i) & 1 else p for i, p in enumerate(rates)]
    flip = linear(cols, switches)
    assert {z ^ flip: n for z, n in image(cols, raw, 64).items()} == law
    x0, x, kept, err = Counter(), Counter(), Counter(), Counter()
    for z, w in root.items():
        x0[z % q] += w
    for z, w in law.items():
        u, v = z % q, z >> b
        e = cube[u ^ off] ^ v ^ z0
        x[u] += w
        err[e] += w
        # Suppress an extra part of one output cell to test the retention cost.
        if e.bit_count() <= b//3:
            kept[u] += w*(1 if (u ^ off) & 1 else 2)
    assert 0 < sum(kept.values()) <= 2*size*size
    ucost = log2(2*size*size/sum(kept.values()))
    ell = m.bit_length()
    available = [0]*q
    for v, w in err.items():
        available[v] = w
    spectrum = walsh(available)
    assert spectrum[0] == size*size
    # Exact second and fourth moments by sampling dual unit vectors with replacement.
    law_mask = Counter({0: 1})
    for j in (1, 2):
        for _ in range(2):
            tmp = Counter()
            for v, n in law_mask.items():
                for i in range(b):
                    tmp[v ^ (1 << i)] += n
            law_mask = tmp
        assert sum(n*spectrum[v] for v, n in law_mask.items()) == sum(
            w*(b-2*e.bit_count())**(2*j) for e, w in err.items())
        assert law_mask[0] <= (2*j*b)**j
    live = tight = tested = 0
    for g in range(1, q):
        # The two-copy scalar and actual Cauchy square before triangle inequality.
        signed = Counter()
        for z, w in root.items():
            signed[z % q] += w*phase(g, z >> b)
        inner = {t: sum(wh*phase(g, z0 ^ cube[h ^ t ^ off])
                        for h, wh in signed.items()) for t in signed}
        beta = sum(signed[t]*inner[t] for t in inner)
        assert beta == spectrum[g]
        sq = sum(x0[t]*inner[t]**2 for t in inner)
        # Every nonzero coordinate character is a nonzero trace character.
        def B(h, k):
            return (g & (cube[h ^ k] ^ cube[h] ^ cube[k])).bit_count() & 1
        char = [sum(B(h, 1 << i) << i for i in range(b)) for h in range(q)]
        assert rank(char) >= b-2
        derivative = 0
        weight = {}
        for t, w in x.items():
            mass = bad = 0
            scale = 1
            for r, p, c in zip(a, rates, loc):
                bit = B(t, c)
                mass += bit*p
                bad += bit
                scale *= (8-2*r) if bit else 8
            weight[t] = mass
            assert 0 <= scale <= size and (bad or scale == size)
            derivative += w*scale
        assert beta*beta <= size*sq <= size*derivative
        tested += 1
        tight += int(beta*beta == size*derivative)
        if not beta:
            continue
        live += 1
        s = bitlog(2*size**4, beta*beta)
        low = {t: w for t, w in x.items() if weight[t] <= 64*s}
        vol = sum(low.values())
        assert 2*size*size*vol >= beta*beta
        for inv in (4, 8):
            good = [sum(w for t, w in low.items() if B(t, h))*inv <= vol for h in loc]
            assert sum(p for p, g0 in zip(rates, good) if not g0) <= inv*s*64
            block = basis([h for h, g0 in zip(loc, good) if g0])
            def project(t):
                return sum(B(t, h) << i for i, h in enumerate(block))
            projected = [project(h) for h in loc]
            assert rank([project(1 << i) for i in range(b)]) >= len(block)-2
            before, event, after = Counter(), Counter(), Counter()
            for t, w in x.items():
                before[project(t)] += w
                if t in low:
                    event[project(t)] += w
                after[project(t)] += kept[t]
            h2 = entropy({0: 1, 1: inv-1})
            assert entropy(event) <= len(block)*h2+1e-9
            assert log2(size*size/max(before.values())) <= s+len(block)*h2+1e-9
            projection_test(before, after, projected, rates, ucost, ell)
    print("b", b, "p", round(2**(-ucost), 7), "H_R(X)", round(entropy(kept), 7),
          "all,nonzero,tight", tested, live, tight)

def comparators():
    # Polynomial column count, high Shannon entropy, small min-entropy.
    for t in (3, 6, 10, 20):
        q = 1 << t
        p = log(t)/q
        c = exp(q/2*log1p(-2*p))
        z, w = c+(1-c)/q, (1-c)/q
        shannon = -z*log2(z)-(q-1)*w*log2(w)
        if t <= 6:
            # Use the group's basis directions and all their binary sums.
            top, bottom = p.as_integer_ratio()
            law = image(range(1, q), [top]*(q-1), bottom)
            total = bottom**(q-1)
            assert abs(law[0]/total-z) < 1e-9
            assert all(abs(law[i]/total-w) < 1e-9 for i in range(1, q))
        print("sparse block", t, "rates", round(shannon/t, 7), round(-log2(z)/t, 7))
    # Exponentially many switches, uniform exact hits whenever a single switch fires.
    q = 1 << 8
    cols = [x ^ (u << 8) for x, u in enumerate(powers(8))]
    assert all(linear(cols, 1 << i) == col for i, col in enumerate(cols))
    p = Fraction(q-1, q)**(q-1)
    print("one hot", q, "p", float(p), "H", 8)
    # All nonzero joint characters tiny even though the flags are dependent.
    for b in (3, 5, 7):
        q = 1 << b
        cube = powers(b)
        freq = [0]*(q*q)
        for h, u in enumerate(cube):
            freq[h | u << b] = 1
        assert max(abs(x) for x in walsh(freq)[1:])**2 == 2*q
    # Subfield basis, with three honest fair input flags and constant second output.
    cube = powers(6)
    def eighth(x):
        for _ in range(3):
            x = multiply(x, x, 6, 67)
        return x
    k = [x for x in range(64) if eighth(x) == x]
    assert len(k) == 8
    basis6 = basis(k+[1 << i for i in range(6)])
    identify = {linear(basis6, i): i for i in range(64)}
    assert len(identify) == 64
    errors = [identify[cube[linear(basis6[:3], i)]] for i in range(8)]
    assert sorted(errors) == list(range(8))
    assert sum(e.bit_count() <= 1 for e in errors) == 4
    print("subfield", basis6, "errors", errors)


def fitted_dependence():
    # Half exact, half independent. At odd b, X and Z are each uniform.
    b = 7
    q, cube = 1 << b, powers(b)
    weights = Counter({h | v << b: (1+q if v == y else 1)
                       for h, y in enumerate(cube) for v in range(q)})
    n = sum(weights.values())
    assert n == 2*q*q
    assert all(sum(w for z, w in weights.items() if z >> i & 1)*2 == n for i in range(2*b))
    err = Counter()
    for z, w in weights.items():
        err[cube[z % q] ^ (z >> b)] += w
    assert 4*sum(w*e.bit_count() for e, w in err.items()) == b*n
    r = 3*b//8
    p = sum(w for e, w in err.items() if e.bit_count() <= r)/n
    ref = sum(e.bit_count() <= r for e in err)/q
    total = 2*b-entropy(weights)
    assert abs(total-(b-entropy(err))) < 1e-9
    assert p*log2(p/ref)+(1-p)*log2((1-p)/(1-ref)) <= total
    print('mean-only', b/4, 'KL', round(total, 9), 'tail', p, 'fitted', ref)


def finite():
    # m=b^2, b a power of two, p>=1/b, radius at most 3b/8.
    for u in (24, 32, 40, 64, 128):
        b = 1 << u
        j = u+1
        ell = 2*u+1
        assert 128*j <= b
        s = 3+2*u+8*j
        # h2(2^-k) <= (k+2)2^-k.
        cap, key = min((Fraction(b+2)+ell*(14+2*u+12*s+2*s*2**k
                    + 12*b*Fraction(k+2, 2**k)), k) for k in range(1, u+1))
        rate = cap/(2*b)
        print("log b", u, "log threshold", key, "excess", float(rate-Fraction(1, 2)))
        if u >= 40:
            assert rate < Fraction(11, 20)


if __name__ == "__main__":
    for b in range(2, 8):
        for seed in (236, 617):
            control(b, seed+b)
    comparators()
    fitted_dependence()
    finite()
