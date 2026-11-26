"""Compare cubic identities of even induced sets with affine vertex generators."""

from itertools import combinations
import argparse


def reduce_row(row, basis):
    while row:
        pivot = row.bit_length() - 1
        if pivot not in basis:
            break
        row ^= basis[pivot]
    return row


def add_row(row, basis):
    row = reduce_row(row, basis)
    if row:
        basis[row.bit_length() - 1] = row


def compare(n, edges):
    terms = [sum(1 << i for i in s)
             for degree in range(4) for s in combinations(range(n), degree)]
    indices = {term: i for i, term in enumerate(terms)}
    neighbors = [0] * n
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    generated = {}
    for i in range(n):
        for multiplier in [0] + [1 << j for j in range(n)]:
            row = 0
            for j in range(n):
                if neighbors[i] >> j & 1:
                    row ^= 1 << indices[multiplier | (1 << j) | (1 << i)]
            add_row(row, generated)
    evaluations = {}
    for s in range(1 << n):
        if any((s >> i & 1) and ((s & nb).bit_count() % 2)
               for i, nb in enumerate(neighbors)):
            continue
        add_row(sum(1 << j for j, term in enumerate(terms)
                    if term & s == term), evaluations)
    kernel = len(terms) - len(evaluations)
    if kernel == len(generated):
        return None
    for j in range(len(terms)):
        if j in evaluations:
            continue
        row = 1 << j
        for pivot in sorted(evaluations):
            if (row & evaluations[pivot]).bit_count() % 2:
                row |= 1 << pivot
        if reduce_row(row, generated):
            return kernel, len(generated), [term for i, term in enumerate(terms)
                                             if row >> i & 1]
    raise AssertionError("dimension mismatch")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--minimal-edges', action='store_true',
                        help='also check every six-vertex graph with fewer than nine edges')
    args = parser.parse_args()
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [edge for j, edge in enumerate(pairs) if (code >> j) & 1]
            assert compare(n, edges) is None, edges
        print(n, 1 << len(pairs), 'graphs passed')
    prism = (list(combinations(range(3), 2))
             + list(combinations(range(3, 6), 2))
             + [(i, i + 3) for i in range(3)])
    kernel, space, _ = compare(6, prism)
    assert (kernel, space) == (24, 23)
    print('prism: vanishing dimension', kernel, 'generated dimension', space)
    support = {'abC', 'acB', 'bcA', 'ABC'}
    support.update(x + y + z for x in 'abc' for y, z in combinations('ABC', 2))
    values = {sum(1 << 'abcABC'.index(x) for x in monomial) for monomial in support}
    for i in range(6):
        for multiplier in [0] + [1 << k for k in range(6)]:
            assert sum((multiplier | (1 << a) | (1 << b)) in values
                       for a, b in prism if i in (a, b)) % 2 == 0
    assert 35 in values  # abC
    print('abC dual certificate passes', len(values), 'nonzero evaluations')
    if args.minimal_edges:
        pairs = list(combinations(range(6), 2))
        for m in range(9):
            for edges in combinations(pairs, m):
                assert compare(6, edges) is None, edges
        print('no six-vertex obstruction with at most eight edges')
