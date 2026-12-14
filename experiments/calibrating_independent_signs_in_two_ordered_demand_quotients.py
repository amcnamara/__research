"""Separate old words given ordered homogeneous checks with unknown column signs.

The guarantee concerns the generated family. Reject ambiguous calibration
except at units of the private local code. No random seed or graph is input.
"""

from dataclasses import dataclass
from itertools import islice

from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import Layer, dot, units


def scale(q, u, v):
    return tuple(a*b % q for a, b in zip(u, v, strict=True))


def independent(q, rows, width):
    return basis(q, basis(q, rows, width), width)


def chunks(w, m):
    return tuple(w[i:i+m] for i in range(0, len(w), m))


def unit_positions(upper):
    m = len(upper[0])
    pivots = tuple(r.index(1) for r in upper)
    if len(set(pivots)) != len(upper) or any(
        row != units(m)[i] for row, i in zip(upper, pivots)
    ):
        raise ValueError("upper lifts must be distinct standard units")
    return pivots


def upper_maps(layer, checks, count):
    """Matrices on the power basis. Each unknown row is a linear functional."""
    s, d = layer.size, layer.blocks
    m = len(layer.lifts[0])
    p = unit_positions(layer.lifts)

    def equations():
        for row in islice(layer.polynomial_rows(), count):
            for h in checks:
                yield tuple(h[i*m+j]*x for i in range(d) for j in p for x in row[i])

    maps = basis(layer.q, equations(), s*s*d)
    if not maps:
        raise ValueError("zero upper map space")
    return maps


def row_signs(layer, upper_map):
    """Factor one block as signed multiplication. Normalize first output positive."""
    q, s = layer.q, layer.size
    rows = chunks(upper_map, s)
    for k in range(1, q**s):
        a = layer.vector(k)
        ordinary = tuple(zip(*(layer.mul(a, e) for e in units(s))))
        if ordinary[0] == rows[0]:
            signs = []
            for got, want in zip(rows, ordinary):
                if got == want:
                    signs.append(1)
                elif got == tuple(-b % q for b in want):
                    signs.append(-1)
                else:
                    raise ValueError("not signed multiplication")
            return tuple(signs)
    raise ValueError("no leading functional")


@dataclass(frozen=True)
class Separation:
    q: int
    orientation: tuple
    local_units: tuple
    old: tuple
    new_checks: tuple
    upper_rows: int
    map_dimension: int
    m: int

    def separate(self, signed):
        """Old coefficient at every block, modulo the one common sign."""
        q = self.q
        w = scale(q, signed, self.orientation)
        if not self.old:
            if any(dot(h, w) % q for h in self.new_checks):
                raise ValueError("outside the kernel")
            return (0,)*(len(w)//self.m)
        candidates = basis(q, (tuple(dot(h, b) for b in self.old)+(dot(h, w),)
                               for h in self.new_checks), len(self.old)+1)
        if len(candidates) != 1 or not candidates[0][-1]:
            raise ValueError("nonunique old component or outside the kernel")
        weights = candidates[0][:-1]
        factor = -pow(candidates[0][-1], -1, q)
        return tuple(factor*dot(weights, col) % q
                     for col in zip(*(b[::self.m] for b in self.old)))


def recover(q, checks, base, lower, upper, blocks, lower_degree, zero_blocks, anchor):
    """Use the public order and a common upper-unit anchor at both primes."""
    m, s = len(base[0]), len(upper)
    n = m*blocks
    p = unit_positions(upper)
    if anchor not in p:
        raise ValueError("anchor must be an upper position")
    checks = tuple(tuple(r) for r in checks)
    zero_blocks = frozenset(zero_blocks)
    idx = tuple(i for i in range(n) if i//m not in zero_blocks)
    cut = basis(q, (tuple(row[j] for j in idx) for row in checks), len(idx))
    h = len(cut) - (blocks-len(zero_blocks))*len(base)
    inputs = len(basis(q, checks, n))
    count = inputs - h - len(base)*blocks - lower_degree*len(lower)
    if h < 0 or count < s:
        raise ValueError("bad dimensions")
    top = Layer(q, blocks, upper, (count+s-1)//s)
    maps = upper_maps(top, checks, count)
    matrices = chunks(maps[0], s*s)
    ratios = tuple(row_signs(top, mat) for mat in matrices)

    local = [(0,)*(m*i)+tuple(row)+(0,)*(m*(blocks-i-1))
             for i in range(blocks) for row in base]
    layer = Layer(q, blocks, lower, lower_degree)
    unrotated = local+layer.generate((layer.vector(1),)*blocks)
    local_dual = basis(q, base, m)
    invisible = tuple(i for i in range(n) if all(not b[i % m] for b in local_dual))

    def diagonal():
        for v in unrotated:
            for a in checks:
                yield scale(q, v, a)
        for i, signs in enumerate(ratios):
            for j, b in zip(p[1:], signs[1:]):
                row = [0]*n
                row[i*m+p[0]], row[i*m+j] = -b, 1
                yield row
        for j in invisible:
            yield (0,)*j+(1,)+(0,)*(n-1-j)

    solutions = basis(q, diagonal(), n)
    if len(solutions) != 1 or not solutions[0][anchor]:
        raise ValueError("unresolved relative signs")
    inv = pow(solutions[0][anchor], -1, q)
    signed = [x*inv % q for x in solutions[0]]
    for j in invisible:
        signed[j] = 1
    if not all(x in (1, q-1) for x in signed):
        raise ValueError("nonbinary signs")
    signs = tuple(1 if x == 1 else -1 for x in signed)

    # The matrices already produce the upper subspace in the received signs.
    generated = list(unrotated)
    for row in islice(top.polynomial_rows(), count):
        z = tuple(x for mat, y in zip(matrices, row)
                  for x in top.lift(tuple(dot(u, y) % q for u in chunks(mat, s))))
        generated.append(scale(q, z, signs))
    calibrated = tuple(scale(q, r, signs) for r in checks)
    constants = [tuple(map(sum, chunks(r, m))) for r in calibrated]
    constants.extend((0,)*j+(1,)+(0,)*(blocks-1-j) for j in zero_blocks)
    old = tuple(tuple(x for x in row for _ in range(m))
                for row in basis(q, constants, blocks))
    if (len(old) != h or len(independent(q, generated+list(old), n)) != inputs or
            any(dot(a, b) % q for a in calibrated for b in generated)):
        raise ValueError("failed the direct sum test")
    return Separation(q, signs, invisible, old, basis(q, generated, n), count, len(maps), m)
