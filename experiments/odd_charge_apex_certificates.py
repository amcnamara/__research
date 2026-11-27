"""Exact moving-charge controls over F3 and simultaneous signed-integer local tables."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product


class Grid:
    def __init__(self, side):
        self.side = side
        self.n = side**2
        self.edges = []
        self.inc = [[] for _ in range(self.n)]
        for u in range(self.n):
            neighbors = []
            if u % side != side-1:
                neighbors.append(u+1)
            if u+side < self.n:
                neighbors.append(u+side)
            for v in neighbors:
                e = len(self.edges)
                self.edges.append((u, v))
                self.inc[u].append((e, 1))
                self.inc[v].append((e, -1))

    def star(self, v):
        return tuple(e for e, _ in self.inc[v])

    @lru_cache(None)
    def components(self, scope):
        """Component labels after deleting the queried edges."""
        banned = set(scope)
        label = [-1]*self.n
        sizes = []
        for root in range(self.n):
            if label[root] >= 0:
                continue
            label[root] = len(sizes)
            queue = [root]
            for u in queue:
                for e, _ in self.inc[u]:
                    v = sum(self.edges[e])-u
                    if e not in banned and label[v] < 0:
                        label[v] = label[root]
                        queue.append(v)
            sizes.append(len(queue))
        giant = max(range(len(sizes)), key=sizes.__getitem__)
        return label, sizes, giant

    def giant_ghosts(self, scope):
        labels, sizes, giant = self.components(scope)
        assert len(scope) < self.side
        assert 4*sizes[giant] > 3*self.n
        return [v for v, c in enumerate(labels) if c == giant]

    def allowed(self, scope, p, ghost):
        labels, sizes, _ = self.components(scope)
        target = [0]*len(sizes)
        target[labels[0]] += 1
        target[labels[ghost]] -= 1
        terms = [[] for _ in sizes]
        for idx, e in enumerate(scope):
            a, b = (labels[v] for v in self.edges[e])
            if a != b:
                terms[a].append((idx, 1))
                terms[b].append((idx, -1))
        constraints = [(row, charge) for row, charge in zip(terms, target) if row or charge]
        return [w for w in product(range(p), repeat=len(scope))
                if all((sum(w[i]*sign for i, sign in r)-c) % p == 0 for r, c in constraints)]


def separator_control(grid):
    middle = grid.side // 2
    transverse = tuple(e for e, (u, v) in enumerate(grid.edges)
                       if u % grid.side == middle-1 and v == u+1)
    assert len(transverse) == grid.side
    for sole_link in transverse:
        scope = tuple(e for e in transverse if e != sole_link)
        assert len(grid.giant_ghosts(scope)) == grid.n
    assert max(grid.components(transverse)[1])*4 <= 3*grid.n
    return len(transverse)


def marginal(words, old, new):
    indices = [old.index(e) for e in new]
    out = Counter(tuple(w[i] for i in indices) for w in words)
    return {w: Fraction(n, len(words)) for w, n in out.items()}


def field_rank(rows, p):
    basis = {}
    for row in rows:
        row = list(row)
        for i in range(len(row)):
            v = row[i]
            if v % p:
                if i in basis:
                    row = [(a-v*b) % p for a, b in zip(row, basis[i])]
                else:
                    basis[i] = [a*pow(v % p, -1, p) % p for a in row]
                    break
    return len(basis)


def bit_hull(words):
    """Binary reduction of an odd-denominator mean and an independent span test."""
    assert len(words) % 2
    mean = tuple(sum(row) % 2 for row in zip(*words))
    origin = words[0]
    diffs = [tuple(x^y for x, y in zip(w, origin)) for w in set(words)]
    rank = field_rank(diffs, 2)
    assert field_rank([*diffs, tuple(x^y for x, y in zip(mean, origin))], 2) == rank
    return mean


def projection_controls(grid):
    side = grid.side
    vertices = [0, 1, side+1, 2*side+2, grid.n-1]
    checked = 0
    for a, b in combinations(vertices, 2):
        scope = tuple(sorted(set(grid.star(a)) | set(grid.star(b))))
        ghosts = grid.giant_ghosts(scope)
        words = grid.allowed(scope, 3, ghosts[0])
        assert words == grid.allowed(scope, 3, ghosts[-1])
        ref = words[0]
        rank = field_rank(([(x-y) % 3 for x, y in zip(w, ref)] for w in words), 3)
        assert len(words) == 3**rank
        for center in (a, b):
            small = grid.star(center)
            # The actual independent small-cut ghost is allowed to move again.
            local = grid.allowed(small, 3, grid.giant_ghosts(small)[-1])
            assert marginal(words, scope, small) == marginal(local, small, small)
            assert all(sum(sign*v for (_, sign), v in zip(grid.inc[center], w)) % 3
                       == (center == 0) for w in local)

            def gates(w):
                one_hot = tuple(int(v == t) for v in w for t in range(3))
                first = int(w[0] != 0 and w[-1] == 1)
                return one_hot + (first, first ^ int(w[0] == 2))

            # Fixing a *ternary coordinate* preserves affine-uniform fibers.
            for x in range(3):
                local_gate = [gates(w) for w in local if w[0] == x]
                large_gate = [gates(tuple(w[scope.index(e)] for e in small))
                              for w in words if w[scope.index(small[0])] == x]
                assert bit_hull(local_gate) == bit_hull(large_gate)
                checked += 1
    return checked


def global_control():
    """Exhaust all 531441 ternary and 4096 binary edge words on a 3-by-3 grid."""
    grid = Grid(3)
    outcomes = []
    for p in (2, 3):
        scopes = [grid.star(0), tuple(sorted(set(grid.star(0)) | set(grid.star(1))))]
        ghosts = (4, 8)
        lookup = {tuple((int(v == 0)-int(v == ghost)) % p for v in range(9)): ghost
                  for ghost in ghosts}
        unbalanced = (1,)+(0,)*8
        tables = {(ghost, scope): Counter() for ghost in ghosts for scope in scopes}
        for word in product(range(p), repeat=len(grid.edges)):
            charge = tuple(sum(sign*word[e] for e, sign in row) % p for row in grid.inc)
            assert charge != unbalanced
            if charge in lookup:
                for scope in scopes:
                    tables[lookup[charge], scope][tuple(word[e] for e in scope)] += 1
        for (ghost, scope), counts in tables.items():
            allowed = grid.allowed(scope, p, ghost)
            assert set(counts) == set(allowed)
            assert len(set(counts.values())) == 1 and sum(counts.values()) == p**4
        assert all(tables[4, scope] == tables[8, scope] for scope in scopes)
        outcomes.append(p**4)
    return outcomes


def adaptive_control(grid):
    edge = grid.star(0)[0]
    choices = [1, grid.side, grid.side+1]
    old = grid.allowed((edge,), 3, grid.giant_ghosts((edge,))[-1])
    transcript = {}
    for x, site in enumerate(choices):
        scope = tuple(sorted({edge, *grid.star(site)}))
        allowed = grid.allowed(scope, 3, grid.giant_ghosts(scope)[0])
        given = [w for w in allowed if w[scope.index(edge)] == x]
        local = grid.star(site)
        event = lambda w: (w[scope.index(local[0])] + w[scope.index(local[-1])]) % 3 == 0
        for bit in (0, 1):
            transcript[x, bit] = Fraction(old.count((x,)), len(old))*Fraction(
                sum(event(w) == bit for w in given), len(given))
            # Honest single-ghost comparison on the whole adaptive transcript branch.
            other = grid.allowed(scope, 3, grid.n-1)
            assert transcript[x, bit] == Fraction(sum(
                w[scope.index(edge)] == x and event(w) == bit for w in other), len(other))
    assert sum(transcript.values()) == 1
    nonlinear_pin = [w for w in old if w[0] != 0]
    assert Fraction(nonlinear_pin.count((1,)), len(nonlinear_pin)) == Fraction(1, 2)
    assert bit_hull([tuple(int(x == y) for y in range(3)) for (x,) in old]) == (1, 1, 1)
    return len(transcript)


def phase_block(grid, p):
    # Degree at most five ternary characters. Each matrix entry uses only its difference.
    def add(f, g, sign=1):
        out = f.copy()
        for e, a in g.items():
            out[e] = (out.get(e, 0)+sign*a) % p
            if not out[e]:
                del out[e]
        return out

    bases = [{}, {grid.star(grid.side+2)[0]: 1}, {grid.star(3*grid.side+2)[1]: p-1}]
    chars = []
    for base in bases:
        chars.append(base)
        for v in (0, grid.side+1, 4*grid.side+4, grid.n-1):
            chars.append(add(base, dict(grid.inc[v])))
            chars.append(add(base, dict(grid.inc[v]), -1))

    # Conjugates agree in characteristic two.
    chars = list({tuple(sorted(c.items())): c for c in chars}.values())

    def moment(f):
        # A character survives averaging over the cycle space exactly when it is a gradient.
        scope = tuple(sorted(f))
        ghost = grid.giant_ghosts(scope)[-1]
        potential = {0: 0}
        queue = [0]
        for u in queue:
            for e, sign in grid.inc[u]:
                v = sum(grid.edges[e])-u
                forced = (potential[u]-sign*f.get(e, 0)) % p
                if v not in potential:
                    potential[v] = forced
                    queue.append(v)
                elif potential[v] != forced:
                    return None
        return (potential[0]-potential[ghost]) % p

    gram = [[moment(add(b, a, -1)) for b in chars] for a in chars]
    reps = []
    for i, row in enumerate(gram):
        assert row[i] == 0
        if not any(row[j] is not None for j in reps):
            reps.append(i)
    for i, row in enumerate(gram):
        for j, value in enumerate(row):
            mutual = [r for r in reps if gram[r][i] is not None and gram[r][j] is not None]
            # Exact Gram of unit coordinates times cubic roots, including complex phases.
            assert value == ((gram[mutual[0]][j]-gram[mutual[0]][i]) % p if mutual else None)
            assert len(mutual) <= 1
    assert len(reps) == 3 and {v for row in gram for v in row} == set(range(p)) | {None}
    # Independently verify one nonreal and one vanishing entry by direct probability tables.
    for f in (dict(grid.inc[0]), bases[1]):
        scope = tuple(sorted(f))
        words = grid.allowed(scope, p, grid.giant_ghosts(scope)[0])
        counts = Counter(sum(f[e]*w[k] for k, e in enumerate(scope)) % p for w in words)
        z = moment(f)
        if z is None:
            assert all(counts[i] == counts[0] for i in range(p))
        else:
            assert counts == {z: len(words)}
    return gram, len(reps)


def integer_controls(grid):
    # The mode is observable. In each table the inactive grid is fixed identically zero.
    big = tuple(sorted(set(grid.star(0)) | set(grid.star(grid.side+1))))
    scopes = [(), (big[0],), grid.star(0), grid.star(grid.side+1), big]
    max_edges = len(big)
    c2, c3 = 2**max_edges, 3**max_edges
    bez2 = pow(c2, -1, c3)
    bez3 = (1-bez2*c2)//c3
    assert bez2*c2+bez3*c3 == 1 and bez3 < 0
    tables = {}
    mixed_tables = {}
    for scope in scopes:
        signed = {}
        mixed = {}
        for mode, p in enumerate((2, 3)):
            words = grid.allowed(scope, p, grid.giant_ghosts(scope)[-mode])
            scale = (bez2*c2, bez3*c3)[mode]
            assert scale % len(words) == 0
            for w in words:
                zeros = (0,)*len(w)
                value = (mode, w, zeros) if mode == 0 else (mode, zeros, w)
                mixed[value] = Fraction(1, 2*len(words))
                signed[value] = scale//len(words)
        assert sum(signed.values()) == sum(mixed.values()) == 1
        assert set(signed) == set(mixed) and min(signed.values()) < 0
        tables[scope], mixed_tables[scope] = signed, mixed
    comparisons = 0
    for outer in scopes:
        for inner in scopes:
            if set(inner) <= set(outer):
                indices = [outer.index(e) for e in inner]
                for all_tables in (tables, mixed_tables):
                    projected = Counter()
                    for (mode, x, y), value in all_tables[outer].items():
                        key = (mode, tuple(x[i] for i in indices), tuple(y[i] for i in indices))
                        projected[key] += value
                    assert dict(projected) == all_tables[inner]
                comparisons += 1
    return comparisons, min(tables[big].values()), max(tables[big].values())


if __name__ == '__main__':
    grid = Grid(41)
    print("sharp transverse-cut controls", separator_control(grid))
    print("honest binary/ternary global flows on 3-by-3 for each repaired charge", global_control())
    print("conditioned gate/hull checks on 10 star pairs", projection_controls(grid))
    print("adaptive transcript leaves", adaptive_control(grid))
    blocks = [phase_block(grid, p) for p in (2, 3)]
    sizes = [len(matrix) for matrix, _ in blocks]
    # For the indicator of the mode times its carrier's character, the mixture
    # Gram is exactly diag(Gram_binary, Gram_ternary)/2. Distinct modes are disjoint.
    print("carrier phase Gram dimensions and half-mixture rank", sizes, sum(r for _, r in blocks))
    print("Bezout nested scope checks and extrema of signed largest table", integer_controls(grid))
