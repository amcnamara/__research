"""Whole-star rank, sliding rank increments and unavoidable separator dimensions."""

from fractions import Fraction as F
from itertools import combinations, permutations
from math import ceil
from random import Random

from readout_frontier import basis_insert


def rank(blocks):
    basis = {}
    for block in blocks:
        for m in block:
            basis_insert(basis, m)
    return len(basis)


def window_check(blocks, b):
    total = rank(blocks)
    n = len(blocks)
    prefix = [rank(blocks[:i]) for i in range(n+1)]
    width = [p+rank(blocks[i:])-total for i, p in enumerate(prefix)]
    inc = 0
    for i in range(n-b+1):
        gained = prefix[i+b]-prefix[i]
        assert width[i] >= rank(blocks[i:i+b])-gained
        inc += gained
    assert inc <= b*total
    chunk_ranks = sum(rank(blocks[j:j+b]) for j in range(0, n, b))
    assert chunk_ranks-total <= (ceil(n/b)-1)*max(width)
    return width


def tests():
    # A graphical row matroid with b=2 independent edges in every order.
    edges = [(1 << i) ^ (1 << j) for i, j in combinations(range(4), 2)]
    n_orders = 0
    for order in permutations(edges):
        blocks = [[x, x << 4, x << 8] for x in order]
        for b in (1, 2, 3):
            w = window_check(blocks, b)
            if b <= 2:
                assert min(rank(x) for x in combinations(blocks, b)) == 3*b
                assert max(w) >= F(3*len(blocks)-rank(blocks), ceil(len(blocks)/b)-1)
            n_orders += 1
    rng = Random(5981)
    for _ in range(96):
        blocks = [[rng.randrange(1, 1 << 15) for _ in range(rng.randrange(1, 5))]
                  for _ in range(rng.randrange(4, 14))]
        for b in range(1, len(blocks)):
            window_check(blocks, b)
            n_orders += 1
    # A tree of comparisons gives an injective map to even subsets of its actual rows.
    count = 0
    for length in (4, 7, 20):
        for parent in (lambda i: i-1, lambda i: 0, lambda i: (i-1)//2):
            masks = [(1 << i) | (1 << parent(i)) for i in range(1, length)]
            assert rank([masks]) == length-1
            image = {0}
            for m in masks:
                image |= {x ^ m for x in image}
            assert len(image) == 1 << (length-1) and all(x.bit_count() % 2 == 0 for x in image)
            count += len(image)
    degree = 3571320
    assert F(60, degree)*100 < F(17, 10000)
    assert F(60, degree*(1-F(1, 16)))*100 < F(18, 10000)
    return n_orders, count


if __name__ == "__main__":
    print("Ordered block/window tests and exact comparison-tree boundaries", tests())
