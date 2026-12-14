"""One unit marker after taking two independent affine systems in parallel.

The first row of each input is public at both primes. Inputs are Queries
with their source clause masks already in the right sides. The joint
print has no further activation choices and exactly one live position.
"""

from dataclasses import dataclass

from one_common_pair_of_checks_for_all_affine_marker_queries import Queries
from one_pair_of_signed_demand_matrices_for_every_formula_size import Support


@dataclass(frozen=True)
class Joined:
    left: Queries
    right: Queries

    def __post_init__(self):
        for side in (self.left, self.right):
            if not 1 <= side.number or side.size <= 0:
                raise ValueError("missing first question")
            for q in (3, 5):
                if (
                    len(side.left[q]) < side.number
                    or len(side.left[q]) != len(side.neutral[q])
                    or any(len(x) != side.size for x in side.left[q])
                ):
                    raise ValueError("wrong dimensions")

    def entry(self, q, i, j):
        cut = len(self.left.left[q])
        if (
            not 0 <= i < cut + len(self.right.left[q])
            or not 0 <= j < self.left.size + self.right.size
        ):
            raise IndexError((q, i, j))
        if i < cut:
            return int(self.left.left[q][i][j]) % q if j < self.left.size else 0
        if j >= self.left.size:
            return int(self.right.left[q][i - cut][j - self.left.size]) % q
        return -int(self.left.left[q][0][j]) % q if i == cut else 0

    def neutral(self):
        rhs = {}
        for q in (3, 5):
            a = tuple(int(x) % q for x in self.left.neutral[q])
            b = tuple(int(x) % q for x in self.right.neutral[q])
            rhs[q] = a + ((b[0] - a[0]) % q,) + b[1:]
        return rhs

    def host(self):
        rhs = self.neutral()
        size = self.left.size + self.right.size
        rows = {
            q: tuple(tuple(self.entry(q, i, j) for j in range(size)) for i in range(len(rhs[q])))
            for q in (3, 5)
        }
        return Support(Queries(rows, rhs, 1, size), ())

    def separate(self, q, y):
        """Undo the row subtraction on a trial right side."""
        cut = len(self.left.neutral[q])
        a = tuple(y[:cut])
        return a, ((y[cut] + y[0]) % q,) + tuple(y[cut + 1 :])


def miniature(h, enabled):
    """h is the required reply when the extra freedom is disabled."""
    if h not in (0, 1) or enabled not in (0, 1):
        raise ValueError("expected bits")
    r = 1 - h
    return Queries(
        {3: ((1, 1, 0), (0, 1, -int(enabled))), 5: ((1, 1, 0), (0, 1, 0))},
        {3: ((-5 - r) % 3, 0), 5: ((-4 - r) % 5, 1)},
        1,
        3,
    )


def exchange(answer):
    return Joined(miniature(0, answer), miniature(1, 1 - answer))
