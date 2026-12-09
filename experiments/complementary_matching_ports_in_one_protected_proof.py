"""Place one true and one complementary copy of every source permission."""

from dataclasses import dataclass

from recovering_known_row_degrees_in_a_protected_matching_file import (
    build_from_exposure, expose_conflicts,
)
from signed_path_projection_into_known_matching_degrees import signed_image


@dataclass
class PairedProjection:
    n: int
    size: int
    cells: tuple

    def image(self, source):
        return signed_image(self.n, self.cells, source)

    def pull_matching(self, matching):
        if len(matching) != self.size or set(matching) != set(range(self.size)):
            raise ValueError("expected a target permutation")
        old = tuple(matching[:self.n])
        assert set(old) == set(range(self.n))
        return old

    def pull_clique(self, left, right):
        assert len(left)+len(right) >= self.size+1
        old_left = {i for i in left if i < self.n}
        old_right = {j for j in right if j < self.n}
        assert len(old_left)+len(old_right) >= self.n+1
        return old_left, old_right

    def proof(self):
        def acquire(file, host, board):
            products = tuple(z for row in board for z in row)
            positive = {}
            negative = {}
            constants = []
            for cell, z in zip(self.cells, products, strict=True):
                if cell == 0:
                    constants.append((z,))
                elif cell < 0:
                    negative[-cell] = z
                elif cell <= self.n*self.n:
                    positive[cell] = z
            pairs = [(z, negative[label]) for label, z in sorted(positive.items())]
            assert len(pairs) == self.n*self.n
            return expose_conflicts(file, host, board, [*pairs, *constants])

        return build_from_exposure(self.size, acquire)


def packed_projection(n):
    if type(n) is not int or n < 2:
        raise ValueError("expected a source side of at least two")
    if n == 2:
        # The two incoming and two outgoing complements cannot form a detour
        # together with the remaining old matching edge.
        return PairedProjection(n, 3, (1, 2, -4, 3, 4, -1, -2, -3, 5))
    return triangular_projection(n)


def triangular_projection(n):
    if type(n) is not int or n < 2:
        raise ValueError("expected a source side of at least two")
    extra = 1
    while extra*(n+extra-1) < n*n:
        extra += 1
    size = n+extra
    cells = [0]*(size*size)
    for i in range(n):
        for j in range(n):
            cells[i*size+j] = i*n+j+1
    for a in range(n, size):
        cells[a*size+a] = n*n+1
    slots = (i*size+j for i in range(size) for j in range(n, size) if i != j)
    for label in range(1, n*n+1):
        cells[next(slots)] = -label
    return PairedProjection(n, size, tuple(cells))
