"""Price one common adverse batch against modes seeing every public mask.

The 3-name control has 1024 actual masks. On a fixed column project a
mask onto the three genuine, independent tags for 1,2,4. A product of
four columns has 4096 projected matrices. The projection is exact for
these modes. Other Fourier frequencies vanish by summing over the kernel.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
from types import SimpleNamespace

import numpy as np

from check_search_from_aggregate_forced_bias import (
    HashBody, alphabet, parity, physical, public_rows, vector_sum, verify, walsh,
)
from reading_a_forced_mask_by_searching_the_public_hash_bucket import parse, read_source


T = 4
Q = 1 << T
M = 1 << (3*T)


def project(labels, h):
    return sum(parity(labels[x] & h) << i for i, x in enumerate((1, 2, 4)))


def receive(p, labels):
    layout = SimpleNamespace(**{k: getattr(p, k) for k in
                              ('mark', 'n', 'names', 'old', 'prefix', 'D',
                               'start', 'width_bits')}, source=())
    first = {}
    histogram = Counter()
    for h in range(1 << p.D):
        y = project(labels, h)
        first.setdefault(y, h)
        histogram[y] += 1
    assert histogram == Counter({a: 128 for a in range(8)})
    checks = 0
    for subset, sign, a in product(range(8), range(2), range(8)):
        seed = ((subset ^ 7) << 1,)+(0,)*(p.q-2)
        history = p.history(1, 4, seed, first[a], sign)
        arms = public_rows(p, None, history)
        _, eqs, pins, mask = parse(layout, arms)
        cnf = read_source(layout, arms[1])
        admitted = []
        for x in range(8):
            ok = all(any(((x >> (abs(v)-1)) & 1) == (v > 0) for v in row)
                     for row in cnf) and all(not parity(r & (1+2*x)) for r in eqs)
            if ok:
                admitted.append(x)
            for b in range(2):
                expected = ok and ((parity(labels[x] & mask) ^ pins[-1]) == b)
                assert verify(p, pins, b, arms[b], p.complete(pins, b, [x])) == expected
                checks += 1
        assert sum(admitted) == subset
        assert project(labels, mask) == a and pins[-1] == sign
    print('public projections', dict(histogram), 'complete replays', checks)


def row(v, j):
    return v >> (3*j) & 7


def word(v, key, sign):
    return sum((parity(row(v, j) & key) ^ sign) << j for j in range(T))


def answer(target, j, earlier):
    # Sees the final public column before the first prediction. Also
    # depends on previous actual labels, absent on the first prediction.
    bit = target >> j & 1
    last = target >> (T-1)
    discord = j > 0 and ((earlier ^ target) >> (j-1) & 1)
    return bit ^ last ^ int(discord)


def predicted(target):
    # Constants are always escapes. Then try the two orientations.
    codes = {0, Q-1}
    for orient in range(2):
        y = 0
        for j in range(T):
            y |= (answer(target, j, y) ^ orient) << j
        codes.add(y)
    return codes


def no_collision(target, y):
    table = {((y >> j) & 1, answer(target, j, y % (1 << j))) for j in range(T)}
    return all(not ({(0, b), (1, b)} <= table) for b in range(2))


def kernel(subset):
    """Linear space of all even sums, including the zero sum."""
    return {u for u in range(8) if u & subset == u and not parity(u)}


def frame_frequency(p, labels, subset, i):
    """Every possible odd supported frequency decodes by the actual tag map."""
    vals = sorted(x for x in (1, 2, 4) if x & i)
    z = vector_sum(labels[x] for x in vals)
    assert parity(i) and i & subset == i
    assert p.field.unpack(z, p.t) == vals
    assert all(p.verified(x) and x & subset for x in vals)
    return z


def pivot_check(table, pivot, U, sign):
    """One fresh aggregate row; grouped over all retained nuisance rows.
    The function of that row is still evaluated at flexible completions."""
    indices = np.arange(M)
    values = table.reshape(Q, M)
    labels = np.array([parity(i & pivot) for i in range(8)])
    allowed = np.array([all(not parity(i & u) for u in U) for i in range(8)])
    total = tests = 0
    for key in range(1, Q):
        j = (key & -key).bit_length()-1
        J = indices[row(indices, j) == 0]
        offset = np.zeros_like(J)
        for i in range(T):
            if i == j:
                continue
            if key >> i & 1:
                offset ^= row(J, i)
        good = np.ones(len(J), dtype=bool)
        for i in range(T):
            good &= allowed[row(J, i)]
        series = np.array([(-1)**(parity(key & y) ^ (sign & parity(key)))
                           for y in range(Q)]) @ values
        lookup = J[:, None] | ((offset[:, None] ^ np.arange(8)) << (3*j))
        f = series[lookup[good]]
        c = f[:, allowed] @ (1-2*labels[allowed])
        total += int(c.sum())
        spectrum = np.stack([walsh(y) for y in f])
        assert np.array_equal(c * len(U), spectrum[:, [pivot ^ u for u in U]].sum(axis=1))
        tests += len(c)
    assert tests == (Q-1)*((8 // len(U))**(T-1))
    return total


def measured(p, labels, subset, sign, rule):
    # "direct" uses the least accepted word read from the signed bodies.
    # "three" always uses the sum over the same three printed coordinates.
    assert subset
    pivot = subset & -subset
    U = kernel(subset)
    size = len(U)**T
    cap = 1 if rule in ('singleton', 'filtered') else 4
    table = np.zeros(Q*M, dtype=np.int64)
    total = exposure = n = matrix_weight = 0
    column = [0]*T
    for v in range(M):
        expected = word(v, pivot, sign)
        target = word(v, 7, sign) if rule == 'three' else expected
        claims = predicted(target) if cap > 1 else {target}
        forced = all(word(v, i, sign) == expected for i in (1, 2, 4) if i & subset)
        if rule == 'filtered' and not forced:
            claims = set()
        # Uncompute the index, keeping the success flag only for genuine
        # distinct labels. Every listed word has amplitude 1/sqrt(cap*M).
        assert len(claims) <= cap
        matrix_weight += len(claims)
        for y in claims:
            table[v + M*y] = 1
        if not forced:
            continue
        n += 1
        total += int(expected in claims)
        exposure += len(claims)
        if cap > 1:
            assert no_collision(target, expected) == (expected in claims)
            for j in range(T):
                column[j] += answer(target, j, expected % (1 << j)) == (expected >> j & 1)
    assert n*size == M
    if subset == 7 and cap > 1:
        assert total == n and all(2*c == n for c in column)

    spectrum = walsh(table)
    assert int(spectrum @ spectrum) == M*Q*matrix_weight
    hits = energy = eligible = 0
    for key in range(1, Q):
        lanes = [tuple(w ^ (pivot if key >> i & 1 else 0) for w in U)
                 for i in range(T)]
        chosen = (key & -key).bit_length()-1
        for w in product(*lanes):
            eligible += 1
            frame_frequency(p, labels, subset, w[chosen])
            ix = sum(v << (3*i) for i, v in enumerate(w))
            coeff = int(spectrum[key*M+ix])
            hits += (-1 if sign and parity(key) else 1) * coeff
            energy += coeff**2
    assert eligible == (Q-1)*size
    assert hits == size*(Q*total-exposure)
    if rule == 'three':
        assert pivot_check(table, pivot, U, sign) == Q*total-exposure
    assert hits**2 <= eligible*energy
    joint = F(n, M)
    excess = F(Q*total-exposure, Q*n)
    measured_mass = F(energy, Q*M*M*cap)
    required = joint*excess**2 * Q / (cap*(Q-1))
    assert required <= measured_mass <= F(matrix_weight, cap*M)
    if rule == 'filtered':
        assert required == measured_mass
    if rule == 'singleton':
        assert measured_mass == F(Q-1, Q)
        assert (required == measured_mass) == (size == 1)
    return (joint, F(total, n), F(exposure, Q*n), measured_mass, tuple(column))


def all_seeds(p, labels):
    """The three source words are affinely independent. For each actual
    enabled width all three survival bits are therefore independent."""
    weights = [F(0)]*8
    for u, v in product(range(p.q), repeat=2):
        chance = F(1, 1 << (u if v >= 4 else 0))
        for s in range(8):
            k = s.bit_count()
            weights[s] += chance**k * (1-chance)**(3-k) / p.q**2
    assert sum(weights) == 1
    for rule in ('direct', 'three', 'filtered', 'singleton'):
        cap = 4 if rule in ('direct', 'three') else 1
        for sign in (0, 1):
            rho = success = chance = mass = F(0)
            for s in range(1, 8):
                joint, truth, fair, energy, columns = measured(p, labels, s, sign, rule)
                w = weights[s]
                rho += w*joint
                success += w*joint*truth
                chance += w*joint*fair
                mass += w*energy
                if s == 7 and sign == 0:
                    print('three-word control', rule, joint, truth, fair, energy, columns)
            bound = (success-chance)**2/rho * Q/((Q-1)*cap)
            assert mass >= bound
            if rule == 'filtered':
                assert mass == bound
            print('average', rule, sign, 'rho', rho, 'actual', success/rho,
                  'comparator', chance/rho, 'unconditional mass', mass,
                  'bound', round(float(bound), 9))


def long_batch(p, labels):
    """A high rank consistency check accepts few fake labels. Unlike a
    small list, this test gets the whole candidate string as input."""
    t = p.D+7
    rng = Random(7031)
    masks = [rng.getrandbits(p.D) for _ in range(t)]
    strings = {sum(parity(w & m) << j for j, m in enumerate(masks))
               for w in range(1 << p.D)}
    assert len(strings) == 1 << p.D
    rows = (12,)+(0,)*(p.q-2)  # admits exactly 1
    for sign in (0, 1):
        answer = 0
        for j, m in enumerate(masks):
            h = p.history(1, 4, rows, m, sign)
            b = parity(labels[1] & m) ^ sign
            answer |= b << j
            for arm, raw in enumerate(public_rows(p, None, h)):
                assert verify(p, h, arm, raw, p.complete(h, arm, [1])) == (b == arm)
        offset = sign*((1 << t)-1)
        assert answer ^ offset in strings
        hits = sum(1 for fake in range(1 << t) if fake ^ offset in strings)
        assert hits*128 == 1 << t
        print('full-label consistency', t, sign, 'hits', hits, 'of', 1 << t)


def main():
    p = HashBody(3, [c for i, c in enumerate(alphabet(3)) if i not in (1, 2, 4)])
    labels = [p.field.tag(x, p.t) for x in range(8)]
    e = vector_sum(labels[x] for x in (1, 2, 4))
    assert p.field.unpack(e, p.t) == [1, 2, 4] and not p.verified(1 ^ 2 ^ 4)
    for target in range(Q):
        assert predicted(target) == {y for y in range(Q) if no_collision(target, y)}
    wrong = sum(len(predicted(target)) < 4 for target in range(Q))
    assert wrong
    print('tested truth/target pairs', Q*Q, 'duplicate claims at', wrong, 'targets')
    receive(p, labels)
    physical(p, labels)
    physical(HashBody(3, alphabet(3)), labels, True)
    all_seeds(p, labels)
    long_batch(p, labels)


if __name__ == '__main__':
    main()
