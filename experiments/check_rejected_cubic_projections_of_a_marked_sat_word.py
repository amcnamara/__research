"""Check what the rejected scalar equations reveal on canonical SAT syndromes.

The two inputs at each size use opposite signs. The positive inference sees
only signed clauses. The negative construction uses the public false sector.
An actual solution is used separately to score the ambiguity.
"""

from itertools import product
from types import SimpleNamespace

from check_projected_sat_slices_at_full_degree_field_points import (
    basis, bits, dot, verify,
)
from check_projections_of_unique_three_sat_syndromes import (
    Program, Pseudo, active, encoded_weight, encoder_rows, qsize, selection,
)
from check_protected_offsets_by_full_binary_prism_tensors import gate_space


def structure(rows):
    blocks, conflict = gate_space(rows)
    n = sum(map(len, blocks))
    return SimpleNamespace(n=n,
                           groups=[sum(1 << i for i in g) for g in blocks],
                           bad=[sum(1 << j for j in range(n) if conflict(i, j))
                                for i in range(n)])


def odd_basis(n, q, w):
    """Use only actual field forms, returning once they span the space."""
    pivots = {}
    for z in range(2, q):
        rows = encoder_rows(n, q, z)
        first = next((r for r in rows if dot(r, w)), None)
        if first is None:
            continue
        for r in rows:
            y = r if dot(r, w) else r ^ first
            assert dot(y, w)
            v = y
            while v.bit_length() in pivots:
                v ^= pivots[v.bit_length()][0]
            if v:
                pivots[v.bit_length()] = (v, y)
        if len(pivots) == n:
            return tuple(y for _, y in pivots.values()), z
    raise AssertionError("incomplete odd span")


def solve_odd(rows):
    pivots = {}
    for x in rows:
        v = (x << 1) | 1
        while v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        assert v > 1
        pivots[v.bit_length()] = v
    w = 0
    for k, v in sorted(pivots.items()):
        if dot(v >> 1, w) != (v & 1):
            w |= 1 << (k-2)
    assert all(dot(x, w) for x in rows)
    return w


def forced_diagonal(rows):
    # If i has no compatible label in one group, T_ij* vanishes for j in it.
    # Hence H_i* vanishes. In the second pass only the scalar diagonal
    # is forced zero, using H. Alternating cubic terms may remain.
    c = structure(rows)
    live = (1 << c.n)-1
    sizes = []
    for _ in range(2):
        live = sum(1 << i for i in bits(live)
                   if all(g & live & ~c.bad[i] for g in c.groups))
        sizes.append(live.bit_count())
    assert all((live & g).bit_count() == 1 for g in c.groups)
    assert all(not c.bad[i] & live for i in bits(live))
    return c, sizes, live


def positive():
    for tag in range(2):
        desired = (0, tag, 0, 1, 1)
        rows = [tuple(-i if b else i for b, i in zip(v, scope))
                for scope in ((1, 2, 3), (3, 4, 5))
                for v in product(range(2), repeat=3)
                if v != tuple(desired[j-1] for j in scope)]
        c, sizes, d = forced_diagonal(rows)
        q = qsize(c.n)
        # The normalized diagonal is unique. A contraction to zero would
        # force dot(x,d)=0. Its converse holds by taking the selector cube.
        reject, last = odd_basis(c.n, q, d)
        a = solve_odd(reject)
        assert a == d and (a >> 3 & 1) == tag
        assert len(basis(reject)) == c.n == 108
        print("Signed forced, block rank, support sizes, diagonal rank, "
              "reject rank, last z, odd mass", tag, len(basis(c.groups)),
              sizes, c.n, len(reject), last, encoded_weight(a, q))


def retract(cube, u, x):
    """Apply I + u x^T to all three binary slots. Use packed third fibers."""
    assert dot(x, u)
    m = [sum(dot(col, x) << j for j, col in enumerate(row)) for row in cube]
    q = sum(dot(v, x) << j for j, v in enumerate(m))
    result = []
    for i, row in enumerate(cube):
        image = []
        for j, col in enumerate(row):
            if u >> i & 1:
                col ^= m[j]
                if u >> j & 1:
                    col ^= q
            if u >> j & 1:
                col ^= m[i]
            image.append(col ^ u if dot(col, x) else col)
        result.append(image)
    return result


def diagonal(cube):
    return sum((r[j] >> j & 1) << j for j, r in enumerate(cube))


def check(c, cube, x=0):
    h = [r[j] for j, r in enumerate(cube)]
    verify(c, cube, h, x)
    return h


def expand(v):
    return [[v.fiber(i, j)[1] for j in v.masks] for i in v.masks]

def hostile(tag):
    p = Program(tag)
    c = structure(p.rows)
    a, b = Pseudo(p, 0), Pseudo(p, 1)
    n = c.n
    assert n == 899 and len(c.groups) == 147
    w, v = a.diagonal(), b.diagonal()
    u = w ^ v
    assert list(bits(u)) == [2, 3, 104, 106]
    for i in bits(u):
        assert {a.masks[i].bit_count(), b.masks[i].bit_count()} == {0, 9}
        assert all(not a.masks[j] and not b.masks[j] for j in bits(c.bad[i] & ~u))
    assert all(not dot(g, u) for g in c.groups)
    q = qsize(n)
    keep, last = odd_basis(n, q, u)
    assert len(basis(keep)) == n and q == 65536
    # A full-degree field position, chosen without inspecting the true word.
    x = encoder_rows(n, q, 2)[10]
    assert dot(x, u)
    cubes = []
    for old in (a, b):
        cube = expand(old)
        cubes.append(cube)
        h = check(c, cube)
        assert diagonal(cube) == old.diagonal()
        hx = sum(dot(r, x) for r in h)
        assert hx
        changed = retract(cube, u, x)
        new = check(c, changed, x)
        assert h != new
        assert diagonal(changed) == (v if dot(x, w) else w)
        print("Forced, old tag, ordered fibers, Hx, old dot, new dot",
              tag, (old.diagonal() >> 3) & 1, n*n, hx, dot(x, old.diagonal()),
              dot(x, diagonal(changed)))
        del changed
    # Score the two candidates only after constructing the mask from the
    # false sector and verifying the literal retractions.
    active(p)
    true = selection(p, a, ())
    assert dot(x, true)
    wrong = true ^ u
    mixed = [[ca ^ cb ^ (true if true >> i & true >> j & 1 else 0)
              for j, (ca, cb) in enumerate(zip(ra, rb))]
             for i, (ra, rb) in enumerate(zip(*cubes))]
    check(c, mixed)
    assert diagonal(mixed) == wrong and wrong >> 3 & 1 != tag
    assert all((wrong & g).bit_count() == 1 for g in c.groups[:p.n])
    assert [j for j, g in enumerate(c.groups) if (g & wrong).bit_count() == 3] == [p.n+7]
    print("Block rank, accepted basis size, last z, guaranteed mass, "
          "true and wrong marker, mixed diagonal weight",
          len(c.groups), len(keep), last, encoded_weight(u, q), tag,
          wrong >> 3 & 1, wrong.bit_count())


class Many(Program):
    def __init__(self, tag, n, pattern):
        super().__init__(tag)
        self.pattern = pattern
        self.extra = []
        for j in range(n-1):
            y = self.new(0)
            self.extra.append(y)
            self.put(0, (1, y if tag ^ (j & 1) else -y, 3))

    def local(self, i, values, tag, active=1, original=None):
        w = super().local(i, values, tag, active, original)
        if i == 0:
            for j, y in enumerate(self.extra):
                w[y] = self.pattern >> (j+1) & 1 if active else self.forced ^ (j & 1)
        return w


def growing(tag, count=10):
    def view(pattern):
        return Pseudo(Many(tag, count, pattern), pattern & 1)
    a = view(0)
    c = structure(a.p.rows)
    d = a.diagonal()
    base = selection(a.p, a, ())
    us = []
    for j in range(count):
        v = view(1 << j)
        u = d ^ v.diagonal()
        assert u.bit_count() == 4 and not any(dot(g, u) for g in c.groups)
        assert not any(u & w for w in us)
        for i in bits(u):
            assert {a.masks[i].bit_count(), v.masks[i].bit_count()} == {0, 9}
            assert all(not a.masks[k] and not v.masks[k] for k in bits(c.bad[i] & ~u))
        us.append(u)
    assert len(basis(us)) == count
    trials = [base]
    for u in us:
        trials += [s ^ u for s in trials]
    assert len(set(trials)) == 2**count
    assert all((g & t).bit_count() == 1 for t in trials for g in c.groups[:a.p.n])
    print("Forced, labels, directions, alternatives, wrong tags",
          tag, c.n, len(us), len(trials), sum(t >> 3 & 1 != tag for t in trials))


if __name__ == "__main__":
    positive()
    for sign in range(2):
        hostile(sign)
        growing(sign)
