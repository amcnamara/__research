"""Use the raw Bob entries in the signed 6,021,190-clause control.

A nonnegative square can invalidate a pointwise pseudoexpectation.
Compare just five distant choices avoiding every large frequency overlap.
"""

from itertools import product

import numpy as np
from checking_a_rank_certificate_against_the_two_printed_words import (
    OFFSET,
    A,
    B,
    G,
    Trial,
    array,
    pattern,
    rank,
)


def check():
    trial = Trial()
    data = trial.source()
    _, changes = trial.responses(data[1])
    print(data[2])
    # Address zero. Using signs on both sides of each character
    # just orients one coefficient of the square.
    y = np.arange(B)[None, :]
    for j in range(10):
        v = array(changes[OFFSET + 7 + j])
        assert np.all(v == y >> j & 1)
    masks = [0] + [sum(1 << (2 * j) for j in p) for p in G]
    char = []
    for mask in masks:
        char.append(np.array([(-1) ** ((i & mask).bit_count()) for i in range(B)]))
    char = np.array(char)
    _, w, psi = pattern()
    root = np.array([2, 1, -1, -1, -1]) @ char
    square = (w * root**2) @ psi.T
    assert set(root) == {0, 4} and square[0, 0] == -8 * B
    code = []
    for a in range(A):
        bits = sum(1 << (2 * j + ((a >> j) & 1)) for j in range(5))
        if max(((i ^ j) & bits).bit_count() for i, j in product(masks, repeat=2)) <= 1:
            code.append(a)
    print("adverse", square[0, 0], "surviving", code)
    assert code == [15, 23, 27, 29, 30, 31]
    code.pop()
    assert min((a ^ b).bit_count() for a, b in product(code, repeat=2) if a != b) == 2
    for a, b in product(code, repeat=2):
        # Every square on this span has the asserted property.
        proj = (char * (w[a] * psi[b])) @ char.T
        assert np.array_equal(proj, (a == b) * B * np.eye(5))
    small = square[np.ix_(code, code)]
    assert rank(small) == 5
    print("positive", np.diag(small), "full rank", rank(square))


if __name__ == "__main__":
    check()
