"""Check the small Hadamard entrance using only written rows, RHS and marker.

The general projection test is in global_moment_test_for_a_prescribed_cubic_syndrome.
This entrance implements its 64-cell chart in the printer's numbered order.
"""

from itertools import combinations, product
from random import Random

import numpy as np

from check_a_majority_of_misleading_prism_syndrome_layers import rows_of, syndrome
from check_inner_product_in_one_marked_regular_prism_coordinate import small_layout, cube
from decode_a_received_marked_regular_syndrome import MiniDecoder, read_bit
from global_moment_test_for_a_prescribed_cubic_syndrome import (
    extend_binary, pin_tests, gram_screen, relations, dot,
)


def forms(x):
    """Evaluate an XOR of the given affine forms by increasing bit index."""
    z = 0
    for y in x:
        z ^= y
    return z


def extract(rows, rhs, mark, stats):
    n = len(rhs)
    if n % 136 or n < 136 or rows.shape != (n, 3):
        return None
    d = n//136
    k = 2*d
    if not 0 <= mark < d:
        return None
    start = d+32
    stop = d+48*k
    raw = rows[start:stop].reshape(16, 3*k-2, 3)
    first = d+3*k*np.arange(16)
    base = first[:, None, None] + 3*np.arange(k)[None, :, None]+np.arange(3)
    if not np.array_equal(raw[:, ::3], base):
        return None
    for i in range(2):
        step = np.zeros(3, dtype=int)
        step[i] = 3
        if not np.array_equal(raw[:, i+1::3], base[:, :-1]+step):
            return None
    # We only need implications of the printed rows. The last circulant
    # can be dropped because all tested representatives must obey the rest.
    signals = np.frombuffer(rhs, dtype=np.uint8)[start:stop].reshape(16, 3*k-2)
    z = signals[:, ::3]
    offsets = np.zeros((16, k, 3), dtype=np.uint8)
    for i in range(2):
        offsets[:, 1:, i] = np.bitwise_xor.accumulate(
            signals[:, i+1::3] ^ z[:, :-1], axis=1)
    offsets[:, :, 2] = z ^ z[:, :1] ^ offsets[:, :, 0] ^ offsets[:, :, 1]
    counts = offsets.sum(axis=1)
    minority = int(np.minimum(counts, k-counts).sum())
    stats['minority'] = minority
    if 32*minority > 64*k:
        return None

    def name(pos):
        if pos < d:
            return 1 << (pos+1)
        j, rest = divmod(pos-d, 3*k)
        layer, port = divmod(rest, 3)
        return (1 << (d+3*j+port+1)) ^ int(offsets[j, layer, port])

    if not (0 <= rows[:start].min() and rows[:start].max() < stop):
        return None
    basis = {}
    if not extend_binary(basis, (forms(name(int(u)) for u in rows[i]) ^ rhs[i]
                                 for i in range(start))):
        return None
    if not extend_binary(basis, ((7 << (d+1+3*j)) ^ int(z[j, 0]) for j in range(16))):
        return None
    normal = [1]
    for i in range(1, d+49):
        if i+1 not in basis:
            normal.append(1 << i)
            continue
        a = basis[i+1] ^ (1 << i)
        out = 0
        while a:
            bit = a & -a
            out ^= normal[bit.bit_length()-1]
            a -= bit
        normal.append(out)
    stats['compressed columns, rank'] = d+48, len(basis)
    table = [0]*16+[normal[d+1+3*j+i] ^ int(2*counts[j, i] > k)
                    for i in range(3) for j in range(16)]
    abc = tuple(product(range(2), repeat=3))
    tensor = {(a, b, c): table[(16 << a)+(4 << b)+(1 << c)] for a, b, c in abc}
    for a, b, c in abc:
        if tensor[a, b, c] != tensor[tuple(sorted((a, b, c)))]:
            return None
    for i, j, h in product(range(4), repeat=3):
        f = forms(tensor[a, b, c] for a, b, c in abc
                  if (i >> a) & (j >> b) & (h >> c) & 1)
        if f != table[16*i+4*j+h]:
            return None
    return tensor, normal[mark+1]


def read(rows, rhs, mark, stats):
    data = extract(rows, rhs, mark, stats)
    if data is None:
        stats['decline'] = 'chart'
        return None
    answer = []
    for b in range(2):
        stats[b] = {}
        if gram_screen(pin_tests(*data, b), 3, stats[b]):
            answer.append(b)
    return answer[0] if len(answer) == 1 else None


def test_moments():
    cases = 0
    for n in range(1, 4):
        words = list(product(range(2), repeat=n))
        for j in range(1, 1 << len(words)):
            keep = [w for i, w in enumerate(words) if j >> i & 1]
            linear = list(relations(keep))
            for w in words:
                m = (1, *w, *(x*y for x, y in combinations(w, 2)))
                fits = all(dot(m, c) == 0 for c in linear)
                # All eight three-bit rows have one circuit, every
                # coefficient nonzero. Seven rows span their affine hull.
                assert fits == (w in keep or n == 3 and len(keep) >= 7)
            cases += 1
    odd = {(i, j): [(0, 1), (1, 0)] for i, j in combinations(range(3), 2)}
    trace = {}
    assert not gram_screen(odd, 4, trace)
    assert trace['failure'] == 'fixed negative direction'
    del odd[0, 2]
    other = {}
    assert gram_screen(odd, 4, other) and other['steps'] > 1
    print("local affine hulls, odd triangle, open path", cases, trace, other)


def test_written():
    m, kernel = small_layout()
    rows = rows_of(m)
    rng = Random(391731)
    old = MiniDecoder(2)
    assert m.size == 1130296 and m.t == 141287
    attempts = set()
    for u, flip, change in product(range(4), range(2), range(2)):
        word = np.frombuffer(m.lift(cube(2, u)), dtype=np.uint8)
        word[m.marker] ^= flip
        expected = int(word[m.marker])
        block = word[m.fixed:m.finish].reshape(16, m.k, 3)
        if change:
            for a, col in product(range(16), range(3)):
                block[a, rng.sample(range(m.k), m.k//512), col] ^= 1
        assert int(word.sum()) <= m.t
        rhs = syndrome(rows, word)
        assert bytes(rhs) not in attempts
        attempts.add(bytes(rhs))
        # Confirm a second realization at the opposite marker is too heavy.
        wrong = np.frombuffer(m.lift(cube(2, u) ^ kernel), dtype=np.uint8)
        wrong[m.marker] ^= flip
        wrong[m.fixed:m.finish] ^= word[m.fixed:m.finish] ^ np.frombuffer(
            m.lift(cube(2, u)), dtype=np.uint8)[m.fixed:m.finish]
        assert int(wrong.sum()) > m.t and syndrome(rows, wrong) == rhs
        assert wrong[m.marker] == 1-expected
        log = {}
        assert read(rows, rhs, m.marker, log) == expected
        assert log['minority'] == change*48*(m.k//512)
        assert log[1-expected]['failure'] == 'local' and log[expected]['steps'] == 1
        assert read_bit(m, rhs, old, {}) == expected
    print("written rows, budget, addresses with both realizations, final trace",
          len(rows), m.t, len(attempts), log)

    # Granted nonlinear comparator. The majority chart must decline.
    w = np.zeros(m.size, dtype=np.uint8)
    target = w[m.fixed:m.finish].reshape(-1, m.k, 3)
    active = np.frombuffer(m.lift(kernel), dtype=np.uint8)[m.fixed:m.finish]
    for i, j in np.argwhere(active.reshape(-1, m.k, 3)[:, 0, :])[:10]:
        target[i, :m.t//10, j] = 1
    rhs = syndrome(rows, w)
    assert int(w.sum()) <= m.t
    log = {}
    assert read(rows, rhs, m.marker, log) is None and log['decline'] == 'chart'
    assert read_bit(m, rhs, old, {}) == 0
    print("old reader wins at weight", int(w.sum()), log)


if __name__ == '__main__':
    test_moments()
    test_written()
