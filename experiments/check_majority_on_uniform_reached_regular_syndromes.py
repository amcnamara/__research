"""Replay the received-bit entry, the entropy prices, and the phase test."""
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

import numpy as np

from check_a_majority_of_misleading_prism_syndrome_layers import (
    check_kernel, rows_of, syndrome,
)
from check_inner_product_in_one_marked_regular_prism_coordinate import (
    cube, small_layout,
)
from majority_on_uniform_reached_regular_syndromes import (
    Evaluation, LinearForms, cost, cube_decoder, read_phase,
)


def log_bounds(x):
    assert isinstance(x, F) and x > 0
    shift = 0
    while x < 1:
        x *= 2
        shift -= 1
    assert x <= 2

    def interval(q):
        r = (q-1)/(q+1)
        v = sum(2*r**i/i for i in range(1, 49, 2))
        return v, v+2*r**49/(1-r*r)

    a, b = interval(x)
    c, d = interval(F(2))
    return shift+a/d, shift+b/c


def entropy_bounds(x):
    lo, hi = log_bounds(x)
    s, t = log_bounds(1-x)
    return -x*hi-(1-x)*t, -x*lo-(1-x)*s


def exponent(fraction, selected):
    q = 1/(8*fraction)
    u, v = entropy_bounds(q)
    y, z = entropy_bounds((q-selected/2)/(1-selected))
    return (fraction*(u-selected-(1-selected)*z),
            fraction*(v-selected-(1-selected)*y))


def rates():
    lo, _ = exponent(F(679, 680), F(16, 17*18))
    assert lo > F(3389, 100000)
    assert lo - F(1, 2048) > F(33, 1000)
    a, b = exponent(F(951, 952), F(896, 951*18))
    assert F(33958802101, 10**12) < a <= b < F(33958802102, 10**12)
    # Test the leading counts in the systematic limit.
    for B in (64**6, 256**6, 1024**6, 65536**6):
        rep = B//3
        core = B*rep
        G = core
        D = 2*core+5*G
        k = 128*D//B
        N = k*B+8*D
        r = (B+17)//18
        f = F(N-G, N)
        l, h = exponent(f, F(k*r, N-G))
        assert abs(l-a) < F(1, 10**10) and abs(h-b) < F(1, 10**10)
    print("rate before discrete terms, asymptotic range", float(lo), float(a), float(b))


def sample_error(rng, w, amount, erasures):
    x = list(w)
    for j, i in enumerate(rng.sample(range(len(w)), amount+erasures)):
        x[i] = x[i] ^ 1 if j < amount else None
    return tuple(x)


def product_word(x, y, z):
    return tuple(a & b & c for a, b, c in product(x, y, z))


def decoding(rng):
    cases = 0
    for q, modulus, length, runs in ((4, 7, 2, 96), (16, 19, 3, 24),
                                     (64, 67, 1, 4), (256, 283, 4, 1)):
        ac = Evaluation(q, modulus, length)
        for j in range(runs):
            data = tuple(rng.getrandbits(1) for _ in range(length))
            if j == 0:
                data = (1,)*length
            w = ac.encoding(data)
            e = rng.randrange((ac.distance-1)//2+1)
            r = sample_error(rng, w, e, ac.distance-1-2*e)
            assert cost(r, w) == ac.distance-1 and ac.decode(r) == w
            cases += 1
    # Seven errors exhaust the outer radius unless a reliability cut
    # erases the seven unreliable rows. Each has five errors in 16.
    ac = Evaluation(16, 19, 3)
    w = ac.encoding((1, 1, 1))
    r = list(w)
    for i in range(7):
        for j in range(1, 10, 2):
            r[16*i+j] ^= 1
    hard = tuple(ac.forms.decode(tuple(r[j:j+16])) for j in range(0, 256, 16))
    assert cost(r, w) == 70 < ac.distance and all(v is not None for v in hard)
    assert ac.outer([ac.index[v] for v in hard]) is None
    assert ac.decode(tuple(r)) == w
    ac = Evaluation(4, 7, 2)
    full = cube_decoder(ac)
    words = [ac.encoding(t) for t in product(range(2), repeat=2)]
    for _ in range(12):
        a = product_word(*rng.choices(words, k=3))
        b = product_word(*rng.choices(words, k=3))
        word = tuple(x ^ y for x, y in zip(a, b))
        e = rng.randint(0, 107)
        assert full.decode(sample_error(rng, word, e, 215-2*e)) == word
    # On the 64-site miniature check every codeword.
    base = LinearForms(4)
    dec = cube_decoder(base)
    basis = [product_word(*triple) for triple in product(base.words[1:3], repeat=3)]
    for chosen in product(range(2), repeat=8):
        word = tuple(sum(c*v for c, v in zip(chosen, values)) % 2 for values in zip(*basis))
        for e in range(4):
            received = sample_error(rng, word, e, 7-2*e)
            assert dec.decode(received) == word
    print("error/erasure trials, explicit cubic products, all miniature cubic trials",
          cases, 12, 256*4)
    return dec


def caller(m, rows, reader):
    # Compress one auxiliary per pair and ensure both coherent branches
    # use equally many queries. The following is one retained rank string.
    reserved = {m.marker, m.finish}
    discarded = set(range(2*m.c.unpadded+4, m.fixed, 5))
    assert len(discarded) == m.groups
    B, k = m.c.size, m.k
    r, ell = (B+17)//18, k//2+1
    chains = [list(range(m.fixed+3*k*i+j, m.fixed+3*k*(i+1), 3))
              for i in range(len(m.triples)) for j in range(3)]
    chosen = [chains.pop(i) for i in (27, 21, 18, 15)]
    assert len(chosen) == r
    skip = discarded | reserved
    spare = [i for i in range(m.size)
             if not m.fixed <= i < m.finish and i not in skip]
    n = m.size-len(discarded)
    assert len(spare)+k*len(chains) == n-k*r-2
    remaining = chains+[spare[i:i+k] for i in range(0, len(spare), k)]
    coins = 0
    common = np.zeros(m.size, dtype=np.uint8)
    for group in chosen+remaining:
        weight = (ell if group in chosen else
                  (m.t-r*ell-1)*len(group)//(n-k*r-2))
        assert (weight > len(group)//2) == (group in chosen)
        common[group[:weight]] = 1
        coins += comb(len(group), weight).bit_length()-1
    assert int(common.sum())+1 <= m.t
    # Count all rank strings, including ones not individually simulated.
    _, tail = entropy_bounds(F(m.t, n))
    deficit = n*tail-coins+3
    assert deficit < F(4, 100)*m.size
    print("hostile ranks, deficiency per site, literal reads", coins,
          float(deficit/m.size), int(common.sum())+1)
    calls = []
    for bit in (0, 1):
        e = common.copy()
        e[m.marker if bit else m.finish] = 1
        rhs = syndrome(rows, e)
        value, why = read_phase(m, rhs, reader)
        assert (value, why) == (0, "radius")
        calls.append((e, value))
    # Check the sign of a real idle/disclosure comparison, including
    # the file character of each scheduled error at a shared seed.
    rng = np.random.default_rng(99)
    for h in (0, 1):
        for _ in range(8):
            seed = rng.integers(0, 2, m.size, dtype=np.uint8)
            file = np.zeros(m.size, dtype=np.uint8)
            for j in range(3):
                np.bitwise_xor.at(file, rows[:, j], seed)
            file[m.marker] ^= h
            phases = []
            for (e, value) in calls:
                sy = np.frombuffer(syndrome(rows, e), dtype=np.uint8)
                phases.append((int(seed @ sy) ^ int(file @ e) ^ (h*value)) & 1)
            assert phases == [0, h]
    print("disclosed phase comparisons", 32)


def printed(rng, decoder):
    m, _ = small_layout()
    rows = rows_of(m)
    check_kernel(m, rows)
    assert m.size == 1130296 and m.k == 16622 and m.groups+3 == 1204
    for bit in (0, 1):
        e = np.zeros(m.size, dtype=np.uint8)
        indices = rng.sample(range(m.size-1), m.t-bit)
        e[[i+(i >= m.marker) for i in indices]] = 1
        e[m.marker] = bit
        rhs = syndrome(rows, e)
        got = read_phase(m, rhs, decoder)
        assert got == (bit, "verified")
        print("short, nonzero checks, recovered", int(e.sum()), sum(rhs), got)
        e[:] = 0
        e[m.marker] = bit
        for i in (5, 6, 7, 9):
            e[m.fixed+3*m.k*i:m.fixed+3*m.k*(i+1):3] = 1
        rhs = syndrome(rows, e)
        assert int(e.sum()) == 66488+bit and sum(rhs) == 199464+3*bit
        assert read_phase(m, rhs, decoder) == (0, "radius")
        e = np.frombuffer(m.lift(cube(2, bit+2)), dtype=np.uint8)
        assert e[m.marker] == bit and int(e.sum()) <= m.t
        assert read_phase(m, syndrome(rows, e), decoder) == (0, "coset")
        print("pure cube, marked bit, decision", int(e.sum()), bit, 0)
    caller(m, rows, decoder)


if __name__ == "__main__":
    rates()
    random = Random(117)
    printed(random, decoding(random))
