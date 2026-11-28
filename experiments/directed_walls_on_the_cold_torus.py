"""Exact directed walls, complete draws and proposal scores on the four-row NO torus."""

from bisect import bisect_right
from fractions import Fraction
from itertools import accumulate
from random import SystemRandom

from straight_walls_on_the_cold_torus import column_defects


GROUND = tuple(x for x in range(16) if column_defects(x, 1).bit_count() == 1)


def integer_pick(weights, rng):
    cumulative = list(accumulate(weights))
    return bisect_right(cumulative, rng.randrange(cumulative[-1]))


class PeriodicStrip:
    """Integer transfer with the first spin fixed to zero to count each defect once."""

    def __init__(self, width, activity, kind):
        if type(width) is not int or width < 3:
            raise ValueError("a square torus needs at least three columns")
        if kind not in ("wall", "trivial", "target"):
            raise ValueError("unknown strip sector")
        self.width = width
        self.activity = Fraction(activity)
        if self.activity <= 0:
            raise ValueError("activity must be positive")
        self.states = GROUND if kind == "wall" else tuple(range(16))
        power = 4 if kind == "wall" else 8
        p, q = self.activity.as_integer_ratio()
        self.unit = q**power
        weights = [p**d*q**(power-d) for d in range(power+1)]
        self.matrix = []
        for x in self.states:
            vertical = column_defects(x, int(kind != "trivial")).bit_count()
            self.matrix.append(tuple(0 if kind == "wall" and y == (x ^ 15)
                                     else weights[vertical+(x ^ y).bit_count()]
                                     for y in self.states))
        self.starts = [i for i, x in enumerate(self.states) if not (x & 1)]
        self.suffix = {}
        for root in self.starts:
            masses = [tuple(int(i == root) for i in range(len(self.states)))]
            for _ in range(width):
                masses.append(tuple(sum(a*b for a, b in zip(row, masses[-1]))
                                    for row in self.matrix))
            self.suffix[root] = masses
        self.root_weights = [self.suffix[i][width][i] for i in self.starts]
        self.total = sum(self.root_weights)
        self.partition = Fraction(self.total, self.unit**width)

    def draw(self, rng):
        root = self.starts[integer_pick(self.root_weights, rng)]
        path = [root]
        backward = self.suffix[root]
        for remaining in range(self.width-1, 0, -1):
            row = self.matrix[path[-1]]
            weights = [a*b for a, b in zip(row, backward[remaining])]
            path.append(integer_pick(weights, rng))
        return tuple(self.states[i] for i in path)


def lift_columns(model, cols, rng):
    """Draw both the native spin lift and the free old pad bits."""
    if len(model.grid.sites) != 4 or len(model.grid.sites[0]) != len(cols):
        raise ValueError("native layout has the wrong dimensions")
    offset = rng.randrange(2)
    result = {name: offset ^ ((cols[j] >> i) & 1)
              for i, row in enumerate(model.grid.sites) for j, name in enumerate(row)}
    result.update((name, rng.randrange(2)) for name in model.free)
    return result


class DirectedWallProposal:
    def __init__(self, width, activity):
        self.wall = PeriodicStrip(width, activity, "wall")
        self.trivial = PeriodicStrip(width, activity, "trivial")

    def draw_columns(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        wall, source = self.wall.draw(rng), self.trivial.draw(rng)
        return tuple(a ^ b for a, b in zip(wall, source))

    def draw_word(self, model, rng=None):
        rng = SystemRandom() if rng is None else rng
        return lift_columns(model, self.draw_columns(rng), rng)

    def score(self, columns):
        """Marginal probability of this defect, summed over all admissible walls."""
        x = tuple(columns)
        if len(x) != self.wall.width or any(c not in range(16) for c in x):
            raise ValueError("expected a complete four-bit column record")
        if x[0] & 1:
            x = tuple(c ^ 15 for c in x)
        total = 0
        for root in self.wall.starts:
            mass = [int(i == root) for i in range(len(GROUND))]
            for a, b in zip(x, (*x[1:], x[0])):
                following = [0]*len(GROUND)
                for i, h in enumerate(GROUND):
                    source_row = self.trivial.matrix[a ^ h]
                    for j, k in enumerate(GROUND):
                        following[j] += mass[i]*self.wall.matrix[i][j]*source_row[b ^ k]
                mass = following
            total += mass[root]
        return Fraction(total, self.wall.total*self.trivial.total)
