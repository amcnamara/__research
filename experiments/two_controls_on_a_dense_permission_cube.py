"""Activation cube with two distinct first-query promises and explicit linear tests.

Coordinates 2*l+u are independently active signed clauses, l=(i*t+j)*t+k,
u=0,1. Two more coordinates control the sibling trial.  Raw permissions are
the complements of these bits. Grouped rows below retain only affine
functions of the public coordinates.
"""

from itertools import product

from visible_clauses_on_two_fixed_demand_matrices import clean


class Cube:
    def __init__(self, t, target):
        if t < 2 or target not in (0, 1):
            raise ValueError("cube")
        self.t, self.target = t, target
        self.n, self.r = 7 * t - 4, t**3
        z = 1 - 2 * target
        a, d, b, c = [tuple(range(h, h + t)) for h in range(3, 3 + 4 * t, t)]
        rows = []
        fresh = iter(range(3 + 4 * t, self.n + 1))
        for v in (a, b, c):
            chain = (z, *v)
            while len(chain) > 3:
                w = next(fresh)
                rows.append((*chain[:2], w))
                chain = (-w, *chain[2:])
            rows.append(chain)
        assert next(fresh, None) is None
        for x, y in zip(a, d, strict=True):
            rows.extend(((z, -x, y), (z, x, -y), (-2, x, y), (-2, -x, -y)))
        for v in b + c:
            rows.extend(((-z, v, 2), (-z, v, -2)))
        switches = [
            (-v[i], -b[j], -c[k]) for i, j, k in product(range(t), repeat=3) for v in (a, d)
        ]
        switches.extend(((-z, -b[0], -c[0]), (-z, 2, -b[0])))
        self.core = tuple(map(clean, rows))
        self.owners = tuple(map(clean, switches))
        assert len(set(self.core + self.owners)) == len(self.core) + 2 * self.r + 2
        self.stop = 1 << (2 * self.r)
        self.split = 2 * self.stop

    def formula(self, mask):
        if not 0 <= mask < 2 * self.split:
            raise ValueError("activation")
        return self.core + tuple(row for j, row in enumerate(self.owners) if mask >> j & 1)

    def outcomes(self, mask):
        """Existence at target and sibling, in that order."""
        blocks = self.t**2
        free = any((mask >> (2 * l) & 3) == 0 for l in range(self.r))
        side = sum(1 << (2 * i) for i in range(blocks))
        mixed = any(
            (mask & (side << j)) and (mask & (side << (j + 1)))
            for j in range(0, 2 * self.r, 2 * blocks)
        )
        return free, not (mask & self.stop or (mask & self.split and mixed))

    def rejection(self, x, signed):
        """One owner per pair. Dense mode keeps the even parity code."""
        if signed:
            if not 0 <= x < 1 << self.t:
                raise ValueError("bank code")
            return self.split | sum(
                1 << (2 * l + ((x >> (l // (self.t**2))) & 1)) for l in range(self.r)
            )
        if not 0 <= x < 1 << (self.r - 1):
            raise ValueError("pair code")
        x = 2 * x + (x.bit_count() & 1)
        return sum(1 << (2 * l + ((x >> l) & 1)) for l in range(self.r))


def exchange(x, y):
    """Trade two differently occupied pairs, preserving each coordinate sum."""
    only_x = x & ~y
    first = only_x & -only_x
    only_y = (y & ~x) & ~(3 << (2 * ((first.bit_length() - 1) // 2))) if first else 0
    second = only_y & -only_y
    if not second:
        raise ValueError("need two different pairs")
    return x - first + second, y - second + first


class Grouped:
    """Compile groups of affine upper bounds. A row mask denotes a sum
    over the indicated bits, using permissions for exact, activations
    for signed. Last group is substituted into the threshold row(s).
    """

    def __init__(self, cube, hidden, signed):
        self.cube, self.signed = cube, signed
        if signed:
            base = sum(1 << (2 * j) for j in range(cube.t**2))
            pairs = [(base << i, base << (i + 1)) for i in range(0, 2 * cube.r, 2 * cube.t**2)]
        else:
            pairs = [(1 << i, 2 << i) for i in range(0, 2 * cube.r - 2, 2)]
        if not 0 <= hidden < len(pairs):
            raise ValueError("group count")
        self.rows = [
            tuple(sum(column) for column in product(*pairs[i :: hidden + 1]))
            for i in range(hidden + 1)
        ]

    def solve(self, mask):
        """Return canonical hidden values, or None if no feasible lift."""
        bits = mask if self.signed else ~mask
        # Maximizing each hidden variable helps every final row.
        z = tuple(min((bits & r).bit_count() for r in group) for group in self.rows[:-1])
        if self.signed:
            e = int(bool(mask & self.cube.stop))
            s = int(bool(mask & self.cube.split))
            big = self.cube.r + 2
            scale, goal = 1, big * (1 - e) - (big - 1) * s
        else:
            scale, goal = 2, 2 - ((bits >> (2 * self.cube.r - 2)) & 3).bit_count()
        paid = sum(z)
        if all(scale * (paid + (bits & r).bit_count()) >= goal for r in self.rows[-1]):
            return z
        return None

    def cost(self):
        return len(self.rows) - 1, sum(map(len, self.rows))
