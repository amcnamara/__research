"""A one-pad-bit boundary at the same address direction of rank twice the budget."""

import numpy as np
from math import comb
from check_both_verified_words_at_one_more_wrong_prism_chain import (
    packet, dense_word, image, half, raw_components, checked_pair)
from check_rank_two_t_masks_on_actual_paired_addresses import placement


def translated():
    a, f, m, rows = packet()
    kernel = dense_word(m, a.encode(a.outer.words[1, 2]))
    raw_components(m, rows, kernel, dense_word(m, a.encode(a.outer.words[2, 3])))
    assert not image(rows, kernel).any()
    # Period-three padding, isolated from the other rows.
    tail = m.size-m.finish
    assert tail == 1066257 and tail % 3 == 0
    assert rows[:m.finish].max() < m.finish
    for j in range(3):
        assert np.array_equal(rows[m.finish:, j], m.finish+(np.arange(tail)+j) % tail)
    target = a.encode(a.outer.words[3, 3])
    v = dense_word(m, target)
    sigma = image(rows, v)
    j = int(v.sum())
    assert j == 576578 and int((v ^ kernel).sum()) == 2*m.t+2
    assert not v[2*m.c.unpadded:m.fixed].any() and not v[m.finish:].any()
    sites, found = placement(m, rows, bytearray(sigma), 0)
    assert np.array_equal(v, found)
    U = np.zeros(m.size, dtype=np.uint8)
    U[sites] = 1
    assert U.sum() == 2*m.t and np.all(U >= v) and np.any(kernel > U)
    assert not U[2*m.c.unpadded:m.fixed].any() and not U[m.finish:].any()
    u = m.t-j//2
    assert u == 104830 and 3*(u+1) < tail
    balanced = half(m, {i for i, b in enumerate(target) if b})
    balanced[:m.c.unpadded] = v[:m.c.unpadded]
    assert np.all(balanced <= v) and int(balanced.sum())*2 == j
    assert comb(j,j//2).bit_length()==576569
    print('rank', len(sites), 'paired count bit length', comb(j, j//2).bit_length())
    for w in (u, u+1):
        g = np.zeros(m.size, dtype=np.uint8)
        g[m.finish:m.finish+w] = 1
        assert g.sum() == w <= m.t
        x = g ^ balanced
        y = x ^ v
        s = image(rows, x)
        assert np.array_equal(s ^ sigma, image(rows, y))
        assert x.sum() == y.sum() == m.t+(w-u)
        assert np.array_equal(image(rows, g ^ v) ^ sigma, image(rows, g))
        print('pad', w, 'weights', int(x.sum()), int(y.sum()))
        ok, left, right, costs = checked_pair(m, f, rows, sigma, s)
        assert ok == (w == u)
        if not ok:
            assert left[1] == right[1] == "decline"
        if ok:
            assert costs == [m.t, m.t] and left[0] ^ right[0] == 1


if __name__ == '__main__':
    translated()
