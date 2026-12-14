"""Chosen-sign lists and planted-output controls for quadratic Fourier readout."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import ceil, comb, log, sqrt
from random import Random
import sys

from controlled_sweeps_across_mounted_copy_cycles import CASES, source, bad, words
from quantum_source_fingerprint import fwht, character
from sampling_a_prefix_through_shared_coherent_memory import original_scores


def xor_sum(bits, masks):
    x = 0
    while bits:
        lo = bits & -bits
        bits ^= lo
        x ^= masks[lo.bit_length()-1]
    return x


def read(z, indices):
    return sum(((z >> i) & 1) << j for j, i in enumerate(indices))


def affine_labels(width, charts, sign, p, delta, rng):
    """Disjoint affine guards, each with a fixed affine output on that piece.

    Each chart is (guard masks, guard RHS, output masks, output offset).
    """
    b, n = len(charts), len(charts[0][2])
    draws = ceil(128*b*b/p**2*log(4*(2**n)/delta))
    prefixes = [0]
    for length in range(1, n+1):
        totals = dict.fromkeys(prefixes+[w | (1 << (length-1)) for w in prefixes], 0)
        for _ in range(draws):
            a, target, rows, offset = rng.choice(charts)
            j, t = rng.getrandbits(len(a)), rng.getrandbits(length)
            y = rng.getrandbits(width)
            shift = xor_sum(j, a) ^ xor_sum(t, rows)
            value = b*sign(y)*sign(y ^ shift)*character(j, target)*character(t, offset)
            for w in totals:
                totals[w] += character(t, w)*value
        prefixes = [w for w, c in totals.items() if 4*c >= 3*p*draws]
        if not prefixes or len(prefixes) > 2/p:
            return []
    return sorted(prefixes)


def product_labels(width, pairs, sign, p, delta, rng):
    """List by small marginal tests. Slices are Walsh transformed directly."""
    n, t = len(pairs), 0
    while 2**t*p < 2:
        t += 1
    t = min(t, n)
    size = comb(n, t)*2**t
    draws = ceil(32/p**2*log(2*size/delta))
    tests = []
    for indices in combinations(range(n), t):
        sites = sorted({i for j in indices for i in pairs[j]})
        local = list(range(1 << len(sites)))
        offsets = [xor_sum(z, [1 << i for i in sites]) for z in local]
        images = [sum(((u >> pairs[j][0]) & (u >> pairs[j][1]) & 1) << h
                      for h, j in enumerate(indices)) for u in offsets]
        mass = [0]*(1 << t)
        for _ in range(draws):
            base = rng.getrandbits(width) & ~offsets[-1]
            for label, value in zip(images, fwht(sign(base ^ z) for z in offsets)):
                mass[label] += value**2
        denom = draws*len(local)**2
        assert sum(mass) == denom
        tests.append((indices, {u for u, v in enumerate(mass) if 4*v >= 3*p*denom}))
    prefixes = [0]
    for j in range(n):
        # Only check a set when its last bit has just become available.
        end = [(s, allowed) for s, allowed in tests if s[-1] == j]
        children = prefixes+[z | (1 << j) for z in prefixes]
        prefixes = [z for z in children if all(read(z, s) in allowed for s, allowed in end)]
        if 2**t*p >= 2:
            assert len(prefixes) <= sum(comb(j+1, i) for i in range(min(j+2, t)))
    return sorted(prefixes)


def actual_words(physical):
    n, width = 6, 62
    # Compute the known parity-control solution directly. This supplies
    # the test sign alone. The two readers call only its evaluation.
    rows = source(n//2, "one")
    answer, = [z for z in words(n) if not bad(rows, z)]
    a = sum(x << j for j, x in enumerate(answer))
    ones = (1 << n)-1
    count = Counter()
    def sign(z):
        count["sign"] += 1
        tail = z >> (2*n)
        parity = (tail & (tail >> 1) & 0x5555555555555555).bit_count()
        return character(z, a | (ones << n))*(-1)**parity
    switch = [([1 << (2*n)], w,
               [(1 << j) ^ (w << (n+j)) for j in range(n)], 0) for w in (0, 1)]
    pairs = [(j, n+j) for j in range(n)]
    active = affine_labels(width, switch, sign, F(1, 2), F(1, 32), Random(5710))
    assert active == sorted((a, a ^ ones))
    print("switch", active, count)
    count.clear()
    direct = product_labels(width, pairs, sign, F(1, 2), F(1, 32), Random(5711))
    assert direct == [a]
    print("products", direct, count, "label mass", F(1, 1 << (width-2*n)))
    for mode in CASES:
        rows = source(n//2, mode)
        scores = original_scores(rows, mode, n) if physical else None
        def verify(z):
            word = tuple((z >> j) & 1 for j in range(n))
            if scores is not None:
                assert scores[word] == 3*len(bad(rows, word))
            return not (scores[word] if scores is not None else bad(rows, word))
        hits = [z for z in active if verify(z)], [z for z in direct if verify(z)]
        assert tuple(map(len, hits)) == dict(one=(1, 1), both=(2, 1), none=(0, 0))[mode]
        print(mode, "verified", hits, flush=True)
    for switch in (True, False):
        zero = []
        for z in range(2**(2*n+1)):
            x, y, w = z & ones, (z >> n) & ones, z >> (2*n)
            zero.append(int((x ^ (w*y) if switch else x & y) == 0))
        norm = F(sum(map(abs, fwht(zero))), len(zero))
        assert norm == (2-F(1, 2**n) if switch else F(3, 2)**n)
        print("zero norm", norm, flush=True)

def reference(n, r, ell):
    """Exact signed extrapolation at the square nodes, including its budget."""
    assert 1 <= r <= n and 2 <= ell <= n
    nodes = [F(i*i, 2*ell**2) for i in range(1, ell+1)]
    weights = [(-1)**(i+1)*F(2*comb(2*ell, ell-i), comb(2*ell, ell))
               for i in range(1, ell+1)]
    theta = F(1, 2*ell*(2*ell**2)**r)
    assert max(map(abs, weights)) <= 2 and sum(weights) == 1
    assert all(2*theta <= q**r/ell for q in nodes)
    for j in range(1, ell):
        assert sum(w*q**j for w, q in zip(weights, nodes)) == 0
    return nodes, weights, theta


def plant(n, r, ell, a):
    assert a.bit_count() == r
    nodes, weights, theta = reference(n, r, ell)
    before, after = [], []
    for y in range(1 << n):
        k = y.bit_count()
        terms = [q**k*(1-q)**(n-k) for q in nodes]
        p = sum(terms)/ell
        adjustment = 0
        if y & a == a:
            adjustment = theta*sum(b*w/q**r for b, w, q in zip(terms, weights, nodes))
        before.append(p)
        after.append(p-adjustment+theta*(y == a))
    assert sum(before) == sum(after) == 1 and min(after) >= 0 and after[a] >= theta
    for mask, delta in enumerate(fwht(u-v for u, v in zip(before, after))):
        assert delta == 0 or mask.bit_count() >= ell
    prod = [(z & (z >> n)) & ((1 << n)-1) for z in range(4**n)]
    def lift(hist):
        return [F(1, 2*4**n)+hist[d]/(2*3**(n-d.bit_count())) for d in prod]
    new = lift(after)
    assert sum(new) == 1 and min(new) >= F(1, 2*4**n)
    actual = fwht(u-v for u, v in zip(lift(before), new))
    bound = theta*F(1+2*ell, 2*3**(ell-r))
    for mask, error in enumerate(actual):
        assert abs(error) <= bound
        if (mask | (mask >> n)) & ((1 << n)-1):
            if ((mask | (mask >> n)) & ((1 << n)-1)).bit_count() < ell:
                assert error == 0
    assert max(actual) > 0
    return prod, new, theta, max(map(abs, actual)), bound


def gaussian(labels, law, target, rng):
    # Empirical only. The covariance and orthant proofs are analytical.
    size = len(law)
    total = 0
    trials = 16
    for _ in range(trials):
        x = fwht(sqrt(w)*rng.gauss(0, 1) for w in law)
        f = [1 if v >= 0 else -1 for v in x]
        y = fwht(f)
        assert sum(v*v for v in y) == size**2
        total += sum(v*v for v, z in zip(y, labels) if z == target)
    return F(total, size**2*trials)


def controls():
    rng = Random(5712)
    for r, ell in ((1, 3), (2, 4)):
        samples = []
        for i in (0, 2, 4):
            a = ((1 << r)-1) << i
            labels, law, theta, delta, limit = plant(6, r, ell, a)
            samples.append(gaussian(labels, law, a, rng))
        print("planted", r, ell, theta, "largest covariance shift", delta,
              "bound", limit, "empirical masses", *map(float, samples))
    labels = [sum((((z >> (4*i)) & (z >> (4*i+2)) & 3).bit_count() % 2) << i
                   for i in range(3)) for z in range(4096)]
    samples = []
    for target in range(8):
        total = labels.count(target)
        law = [F(int(z == target), total) for z in labels]
        assert max(map(abs, fwht(law)[1:])) <= F(1, 3)
        samples.append(gaussian(labels, law, target, rng))
    print("parity of products, empirical mass range", float(min(samples)), float(max(samples)))
    # The next sizes are arithmetic comparisons only. No long signs generated.
    n, ell, r = 2**80, 200, 5
    _, _, theta = reference(n, r, ell)
    eta = (1+2*ell)*theta/3**(ell-r)
    reads, cap = 2**120, n**3
    assert theta/8 >= F(1, n*n)
    assert reads**2*eta <= F(1, 1000)
    assert 2*(cap+reads)/comb(n, r) < theta/12
    print("symbolic", theta, "quadratic error", float(reads**2*eta),
          "list chance", float(2*(cap+reads)/comb(n, r)))


if __name__ == "__main__":
    controls()
    actual_words("--physical" in sys.argv)
