"""Plücker relaxation of a framed matching and all ordinary three-row charts."""

from itertools import combinations, permutations, product
from prime_moment_obstruction import BASE, LABELS, image, violation
from quadratic_pair_dichotomy import rank


def framed_host(adjacency, labels, transform, terminal_edges):
    n = len(adjacency)
    signatures = [image(transform, p) for p in labels]
    marks = sum((v.bit_count() % 2) << i for i, v in enumerate(signatures))
    rows = [0] * (n + 4)
    for h, (i, j) in enumerate(combinations(range(3), 2)):
        if terminal_edges >> h & 1:
            rows[i] |= 1 << j
            rows[j] |= 1 << i
    for i, old_row in enumerate(adjacency):
        toggled = old_row ^ (marks ^ (1 << i)) if marks >> i & 1 else old_row
        rows[i + 3] = (toggled << 3) | signatures[i]
        for h in range(3):
            rows[h] |= ((signatures[i] >> h) & 1) << (i + 3)
    rows[-1] = 7
    for i in range(3):
        rows[i] |= 1 << (n + 3)
    return rows


def linear_coordinate_supported(rows):
    n = len(rows)
    position = {t: 1 << i for i, t in enumerate(combinations(range(n), 3))}
    constraints = []
    for i, row in enumerate(rows):
        for j in range(n):
            if j != i:
                constraints.append(sum(position[tuple(sorted((i, j, k)))] for k in range(n)
                                       if k != j and row >> k & 1))
    # The terminal coordinate is free on the kernel iff its row is independent.
    return rank(constraints + [1]) > rank(constraints)


def explicit_block():
    rows=(62,49,41,21,11,7)
    triples=list(combinations(range(6),3))
    candidate=806691
    coeff={tuple(t): (candidate >> j) & 1 for j,t in enumerate(triples)}
    assert coeff[0,1,2]
    for i in range(6):
        for j in range(6):
            if i==j:
                continue
            assert not sum(coeff[tuple(sorted((i,j,k)))] for k in range(6)
                           if k!=j and rows[i] >> k & 1) % 2
    for colors in product(range(8),repeat=3):
        z=(1,2,4,*colors)
        assert any(c and image(z,row) not in (0,c) for c,row in zip(z,rows))
    return 512


if __name__=='__main__':
    count = 0
    for L in permutations(range(1,8),3):
        if L[0]^L[1]==L[2] or L[0].bit_count()!=2:
            continue
        for tm in range(8):
            if image([3,5,6],tm)!=L[0]:
                continue
            rows = framed_host(BASE, LABELS, L, tm)
            assert linear_coordinate_supported(rows)
            assert all(violation(rows,x) for x in range(7,1 << len(rows),8))
            count += 1
    print(explicit_block(),'normalized planes on the fan obstruction;',count,
          'full three-pin charts passing the linear relaxation and rejecting the target')
