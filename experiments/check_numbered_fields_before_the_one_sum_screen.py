"""Entry regressions. Tiny transforms exercise algebra, not promised sizes."""
from itertools import product
from random import Random

import numpy as np

from check_prescribed_cubic_moments_from_written_matrix_rows import (
    small_layout, rows_of, syndrome, cube,
)
from read_one_integer_from_numbered_syndrome_rows import (
    affine, candidates, code, field_triples, indices, inverse, moduli, read,
    recover_tensor, repeated, transform, xor,
)


def substitution():
    # All right hand sides on the successive leading ternary checks.
    rows = [tuple(j for j in range(4) if j != i) for i in range(4)]
    count = 0
    for h in range(1, 5):
        for rhs in product((0, 1), repeat=h):
            forms = affine(rows[:h], rhs)
            predicted = {tuple((f & (2*z+1)).bit_count() % 2 for f in forms)
                         for z in range(16)}
            real = {v for v in product((0, 1), repeat=4)
                    if all(xor(v[i] for i in row) == b
                           for row, b in zip(rows[:h], rhs, strict=True))}
            assert predicted == real
            count += 1
    assert affine(rows[:1]*2, [1, 0]) is None
    print('affine systems', count)


def transforms():
    rng = Random(570295)
    for q, length in ((4, 3), (16, 7), (64, 1), (256, 4)):
        f = next(moduli(q))
        encoder = list(code(q, f, length))
        left = inverse(encoder, length)
        assert [xor(encoder[i] for i in indices(b)) for b in left] == [
            1 << i for i in range(length)]
        if q >= 64:
            for k, d in ((2, 4), (128, q**6), (258, 2*q**6+1)):
                assert (q, k, d) in candidates(k*q**6+8*d)
        else:
            for _ in range(6):
                # Direct scalar checks, including evaluation zero.
                z = rng.randrange(1 << length)
                got = [(mask & z).bit_count() % 2 for mask in encoder]
                assert got[:q] == [int(i & z & 1) for i in range(q)]
    # Algebraic unit test only. The production enumerator starts at Q=64.
    q = 4
    enc = list(code(q, 7, 3))
    old = list(product(range(3), repeat=3))
    t = {m: (1 << sum(m)) ^ 1 for m in old}
    flat = list(transform(list(t.values()), 3, enc))
    k, d = 5, 29
    forms = [0]*d
    for triple in field_triples(q):
        assert xor(flat[j] for j in triple) == 0
        for _ in range(k):
            forms.extend(flat[j] for j in triple)
    forms.extend([0]*(k*q**6+8*d-len(forms)))
    forms[d+1] ^= 1
    assert repeated(forms, q, k, d) == flat
    assert recover_tensor(flat, enc, 3) == t
    forms[d+1] ^= 2
    assert repeated(forms, q, k, d) is None
    forms[d+1] ^= 2
    for j in range(1+k*q**6//32):
        forms[d+3*k*j] ^= 1
    assert repeated(forms, q, k, d) is None
    flat[-1] ^= 1
    assert recover_tensor(flat, enc, 3) is None
    t[0, 0, 1] ^= 1
    assert recover_tensor(list(transform(list(t.values()), 3, enc)), enc, 3) is None
    print('scalar lengths', [4**2, 16**2, 64**2, 256**2],
          'full affine cells and asymmetric/mixed/over-budget controls', len(flat))


def entry():
    m, _ = small_layout()
    rows = rows_of(m)
    answers = []
    for u, toggle in product(range(4), range(2)):
        word = np.frombuffer(m.lift(cube(2, u)), dtype=np.uint8).copy()
        word[m.marker] ^= toggle
        rhs = syndrome(rows, word)
        log = {}
        got = read(rows, rhs, m.marker, m.t, log)
        assert set(log) == {('miniature',)}
        assert got == word[m.marker]
        answers.append(got)
    assert read(rows, rhs, m.marker, m.t+1, {}) is None
    bad = rows.copy()
    bad[0, 0] = bad[0, 1]
    assert read(bad, rhs, m.marker, m.t, {}) is None
    bad[0, 0] = next(i for i in range(4) if i not in rows[0])
    assert read(bad, rhs, m.marker, m.t, {}) is None
    print('raw entry and three rejections', len(rows), m.t, answers)


if __name__ == '__main__':
    substitution()
    transforms()
    entry()
