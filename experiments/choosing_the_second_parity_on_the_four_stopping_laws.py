"""Independent tests on the four public laws at eight addresses per bank.

NumPy here performs only bounded signed integer operations. The joint Fourier
sum has at most 141120 unit signs per forced law. No random sampling.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product

import numpy as np

from testing_the_first_response_on_numbered_clause_offsets import paired_banks


WORDS = [sum(1 << i for i in pair) for pair in combinations(range(8), 2)]
L = 420, 336
S = L[0]*L[1]


def moments():
    # Direct parity on every permission word. The high byte is the left mask.
    z = np.array([[(-1)**(q & u).bit_count() for u in WORDS]
                  for q in range(256)], dtype=np.int64)
    out = []
    for h in range(2):
        law = np.array([[(x & y).bit_count() == h for y in WORDS]
                        for x in WORDS], dtype=np.int64)
        assert law.sum() == L[h]
        out.append((z @ law @ z.T).ravel())
    m, index = np.unique(np.array(out).T, axis=0, return_inverse=True)
    assert m.shape == (26, 2)
    return m, index.ravel()


def timeout(m):
    # E_0 and E_1 are disjoint early outputs. A dash denotes continuation.
    best_single = best_joint = 0
    for r, s in product(m.tolist(), repeat=2):
        pos = [(1+F(r[h]*s[k], L[h]*L[k]))/2 for h, k in product(range(2), repeat=2)]
        for answers in product((0, 1, '-'), repeat=2):
            def event(y, prob):
                return (answers[0] == y)*prob + (answers[1] == y)*(1-prob)

            for y in (0, 1):
                a, b, c, d = [event(y, p) for p in pos]
                assert a + 2*d <= 4*min(b, c)
                assert a <= 2*min(b, c) and 2*d <= 3*min(b, c)
            e = event(0, pos[1]) + event(1, pos[2])
            a, d = [1-event('-', p) for p in (pos[0], pos[3])]
            best_single = max(best_single, max(a, d)-e)
            best_joint = max(best_joint, a+2*d-4*e)
    assert (best_single, best_joint) == (F(1, 4), 0)
    # Random half. On mismatch predict the other, on equality predict this
    # half. Sometimes continue and scan the full instance instead.
    for u, v, desired in [(F(1, 6), 0, (11, F(21, 2))),
                          (0, F(1, 3), (10, 11)),
                          (F(1, 9), F(1, 9), (F(32, 3), F(32, 3)))]:
        assert F(1, 4)*(1-u) + F(1, 8)*(1-v) == F(1, 3)
        assert (12*(1-(u+v)/2), 12*(1-(3*u+v)/4)) == desired
    print('early stops', best_single, best_joint)


def tables(index, size):
    seen = set()
    masks = np.arange(1 << 16)
    for arr in combinations_with_replacement(range(4), 8):
        w = sum(((u & 1) << i) | ((u >> 1) << (8+i)) for i, u in enumerate(arr))
        a = index[w]
        pairs = np.unique(index*size+index[w ^ masks])
        key = a, tuple(pairs)
        if key not in seen:
            seen.add(key)
            yield a, pairs//size, pairs % size


def scores(m, index):
    t = list(tables(index, len(m)))
    assert (len(t), max(len(z[1]) for z in t), sum(len(z[1]) for z in t)) == (29, 240, 4488)
    d = np.outer(m[:, 0], m[:, 1])-np.outer(m[:, 1], m[:, 0])
    one = F(1, 2)+F(int(abs(d).max()), 4*S)
    same = separate = 0
    for (a, q, r), (b, e, f) in product(t, repeat=2):
        # Pair of sign moments for the second and the product, respectively.
        v = abs(d[a, b])
        q2 = d[np.ix_(q, e)]
        q12 = d[np.ix_(r, f)]
        plus, minus = (np.maximum(v, abs(q2+s*q12)) for s in (1, -1))
        same = max(same, int((plus+minus).max()))
        separate = max(separate, int(plus.max()+minus.max()))
    values = [one]+[F(1, 2)+F(v, 8*S) for v in (same, separate)]
    assert values == [F(5, 8), F(37, 56), F(39, 56)]
    print('one, two fixed, two adaptive', *(str(x) for x in values))


def attain():
    # Use actual numbered ternary slots obtained by single-offset trials.
    # Each strategy reads only the chosen half. Verify conditionally on it
    # before taking the independent product with the ignored half.
    _, fixed, offset = paired_banks()
    orders = list(permutations(range(8), 3))
    for b in (0, 1):
        masks = [(1 << offset[0, b, j]) | (1 << offset[1, b, j]) for j in range(8)]
        counts = [0, 0]
        for x, y in product(WORDS, repeat=2):
            h = (x & y).bit_count()
            if h > 1:
                continue
            counts[h] += 1
            raw = fixed
            for side, word in enumerate((x, y)):
                raw |= sum(1 << offset[side, b, j] for j in range(8) if not word >> j & 1)
            # Permissions and activations give the same paired parity.
            delta = [(raw & mask).bit_count() % 2 for mask in masks]
            assert sum(delta) == 4-2*h
            # h=1 means predict the chosen half, h=0 the other.
            one = fixed_two = adaptive = 0
            for i, j, k in orders:
                one += (not delta[i]) == h
                fixed_two += (not (delta[i] or delta[j])) == h
                first = (raw & (masks[i] ^ masks[j])).bit_count() % 2
                second = (raw & masks[k if first else i]).bit_count() % 2
                adaptive += (not second) == h
            assert (one, fixed_two, adaptive) == ((168, 264, 168), (252, 180, 300))[h]
        assert tuple(counts) == L
    # Six complete copies of the strategy and 64 fair guesses in twelve bits.
    score = (4032*F(39, 56)+32)/4096
    assert score > F(2, 3)
    print('joint instances', sum(L)**2, 'bounded fair clock', score)


if __name__ == "__main__":
    data = moments()
    scores(*data)
    timeout(data[0])
    attain()
