"""Conservation residuals, actual mixed encodings, and fractional cut separation."""
from fractions import Fraction
from itertools import combinations, product
from random import Random
from cohomological_private_agreement import split_occurrences, valid_side

K4 = list(combinations(range(4), 2))


class Gates:
    def __init__(self):
        self.size = 0
        self.gates = []
        self.clauses = []

    def var(self):
        self.size += 1
        return self.size

    def gate(self, inputs, mode):
        x = self.var()
        self.gates.append((x, inputs, mode))
        for u in product((0, 1), repeat=len(inputs)):
            y = int(all(u) if mode == 'and' else any(u) if mode == 'or' else u[0] ^ u[1])
            self.clauses.append([v if not b else -v for v, b in zip(inputs, u)] + [x if y else -x])
        return x

    def fold(self, inputs, mode):
        out = inputs[0]
        for x in inputs[1:]:
            out = self.gate((out, x), mode)
        return out

    def values(self, inputs):
        v = dict(inputs)
        for x, u, mode in self.gates:
            a = [v[i] for i in u]
            v[x] = int(all(a) if mode == 'and' else any(a) if mode == 'or' else a[0] ^ a[1])
        return v


def construct():
    g = Gates()
    inds = []
    demands = [1, 0, 0, 0]
    enabled = []
    for p in (2, 3):
        edges = [[g.var() for _ in range(p+1)] for _ in K4]
        inds.append(edges)
        for group in edges:
            g.clauses.append([g.fold(group, 'or')])
            g.clauses.extend([[-a, -b] for a, b in combinations(group, 2)])
        for j, charge in enumerate(demands):
            near = [(i, 1 if j == u else -1) for i, (u, v) in enumerate(K4) if j in (u, v)]
            cases = []
            for vals in product(range(p+1), repeat=3):
                residual = (sum(a*(0 if x == p else x) for (_, a), x in zip(near, vals)) - charge) % p
                if p in vals or residual == 0:
                    cases.append(g.fold([edges[i][x] for (i, _), x in zip(near, vals)], 'and'))
            yes = g.fold(cases, 'or')
            enabled.append(yes)
            g.clauses.append([yes])
    selector = g.var()
    for group in inds[0][1:]:
        g.clauses.append([-selector, -group[-1]])
    for group in inds[1]:
        g.clauses.append([selector, -group[-1]])
    ports = [g.var() for _ in range(4)]
    total = g.fold(ports, 'xor')
    s = inds[0][0][-1]
    g.clauses.extend(([-total, s], [total, -s]))
    return g, inds, enabled, selector, ports


def check_mixed():
    rng = Random(8531)
    g, inds, yes, selector, ports = construct()
    origin, mixed = split_occurrences(g.clauses)
    totals = [1, 0, 0, 0]
    def evaluate(sides, mode, bits, expected, full=False):
        v = {selector: mode, **{port: (bits >> i) & 1 for i, port in enumerate(ports)}}
        for groups, values in zip(inds, sides):
            for grp, val in zip(groups, values):
                v.update({x: int(j == val) for j, x in enumerate(grp)})
        out = g.values(v)
        failed = {tuple(c) for c in g.clauses if not any(out[abs(l)] == (l > 0) for l in c)}
        assert failed == {(yes[i],) for i in expected}
        if full:
            assert all(any(out[origin[abs(l)]] == (l > 0) for l in c) for c in mixed)
    for p in (2, 3):
        for _ in range(30):
            numeric = tuple(rng.randrange(p) for _ in K4)
            bad = []
            for j, val in enumerate(totals):
                if (sum(x*((u == j) - (v == j)) for x,(u,v) in zip(numeric,K4)) - val) % p:
                    bad.append(j + (4 if p == 3 else 0))
            if p == 2:
                evaluate([numeric, (3,)*6], 1, 0, bad)
            else:
                evaluate([(0,)+(2,)*5, numeric], 0, 0, bad)
    words = [next(vals for vals in product(range(p+1), repeat=6) if vals[0] == p
                  and vals.count(p) == 1 and valid_side(p, K4, totals, vals)) for p in (2,3)]
    for u in range(16):
        if u.bit_count() % 2:
            evaluate(words, 1, u, [], full=True)
    return len(origin), len(mixed)


def kernel(equations, n):
    piv = {}
    for row in equations:
        while row:
            j = row.bit_length()-1
            if j not in piv:
                piv[j] = row
                break
            row ^= piv[j]
    free = [j for j in range(n) if j not in piv]
    for seed in range(1 << len(free)):
        x = sum(((seed >> k) & 1) << i for k, i in enumerate(free))
        for j in sorted(piv):
            if (piv[j] & x).bit_count() % 2:
                x |= 1 << j
        yield x


def split_dual(checks, n):
    # Roles 0..n-1 are paid, role n is pinned in the dual, and an extra role joins all components.
    roles = n+1
    small = []
    for check in checks:
        q = list(check)
        while len(q) > 3:
            small.append(q[:2] + [roles])
            q = [roles] + q[2:]
            roles += 1
        if q:
            small.append(q)
    center = roles
    for j in range(roles):
        small.append([j,j,center])
    roles += 1
    occurrence = [[] for _ in range(roles)]
    cols = []
    rows = 0
    for check in small:
        col = 0
        for j in check:
            occurrence[j].append(rows)
            col |= 1 << rows
            rows += 1
        cols.append(col)
    paid = []
    for j, uses in enumerate(occurrence):
        while len(uses) < 3:
            uses.append(rows)
            rows += 1
        if j < n:
            paid.append(len(cols))
        cols.extend((1 << a) | (1 << b) for a,b in zip(uses,uses[1:] + uses[:1]))
    return cols, paid, occurrence[n][0], rows


def check_separation():
    rng = Random(4481)
    total, duals = 0, 0
    for n in range(2,7):
        for _ in range(14):
            h = [rng.randrange(1, 1 << n) for _ in range(rng.randint(1, n))]
            syndrome = [rng.randrange(2) for _ in h]
            checks = [[j for j in range(n) if a >> j & 1] + ([n] if b else [])
                      for a,b in zip(h, syndrome)]
            cols, paid, pivot, rows = split_dual(checks, n)
            assert all(1 <= c.bit_count() <= 3 for c in cols)
            assert all(2 <= sum((c >> j) & 1 for c in cols) <= 3 for j in range(rows))
            target = sorted(x.bit_count() for x in range(1 << n)
                            if all((a & x).bit_count() % 2 == b for a,b in zip(h,syndrome)))
            costs = sorted(sum(bool(lam & cols[j]) for j in paid)
                           for lam in kernel(cols, rows) if lam >> pivot & 1)
            assert costs == target
            total += 1
            duals += len(costs)
    return total, duals


def check_local_marginals():
    rng = Random(191)
    n = 0
    for p, degree, rhs in product((2,3), (2,3), range(3)):
        if rhs >= p:
            continue
        for _ in range(5):
            weights = [Fraction(rng.randrange(4), 4) for _ in range(degree)]
            coeffs = [rng.randrange(1,p) for _ in range(degree)]
            marginals = [[0]*(p+1) for _ in range(degree)]
            for word in product(range(p+1), repeat=degree):
                star = p in word
                value = sum(a*x for a,x in zip(coeffs,word)) % p
                if not star and value != rhs:
                    continue
                mass = Fraction(1) if star else Fraction(p)
                for j, x in enumerate(word):
                    mass *= weights[j] if x == p else (1-weights[j])/p
                for m,x in zip(marginals,word):
                    m[x] += mass
                numeric = [0 if x == p else x for x in word]
                difference = sum(a*x for a,x in zip(coeffs,numeric)) - rhs
                remainder = difference % p
                assert remainder <= (p-1)*word.count(p)
                assert difference == p*(difference // p) + remainder
            assert all(m == [(1-w)/p]*p + [w] for m,w in zip(marginals,weights))
            n += 1
    return n


def metric_matching(vertices, edges, weights):
    dist = [[0]*vertices for _ in range(vertices)]
    for (i, j), value in zip(edges, weights):
        dist[i][j] = dist[j][i] = value
    for k in range(vertices):
        for i in range(vertices):
            for j in range(vertices):
                dist[i][j] = min(dist[i][j], dist[i][k]+dist[k][j])

    def pair(rest):
        if not rest:
            return 0
        return min(dist[rest[0]][rest[j]] + pair(rest[1:j]+rest[j+1:])
                   for j in range(1, len(rest)))

    return pair(tuple(range(vertices)))


def has_odd_component(vertices, edges, deleted):
    neighbors = [[] for _ in range(vertices)]
    for j, (u, v) in enumerate(edges):
        if not (deleted >> j & 1):
            neighbors[u].append(v)
            neighbors[v].append(u)
    left = set(range(vertices))
    while left:
        component = [left.pop()]
        for u in component:
            for v in neighbors[u]:
                if v in left:
                    left.remove(v)
                    component.append(v)
        if len(component) % 2:
            return True
    return False


def numeric_completion(cols, paid, charge_row, rows, mask):
    # A wildcard drops all incident physical rows. Solve the remaining primal system.
    discarded = 0
    for i, column in enumerate(paid):
        if mask >> i & 1:
            discarded |= cols[column]
    pivots = {}
    rhs = 1 << len(cols)
    for r in range(rows):
        if discarded >> r & 1:
            continue
        row = sum(1 << e for e, column in enumerate(cols) if column >> r & 1)
        if r == charge_row:
            row |= rhs
        while row & (rhs - 1):
            low = row & -row
            if low not in pivots:
                pivots[low] = row
                break
            row ^= pivots[low]
        if row == rhs:
            return False
    return True


def check_blocker_face():
    rng = Random(61141)
    total_joins = total_matchings = total_masks = numeric = metrics = 0
    for vertices in (4, 6):
        edges = list(combinations(range(vertices), 2))
        m = len(edges)
        incident = [[i for i, edge in enumerate(edges) if v in edge] for v in range(vertices)]
        checks = [star + [m] for star in incident]
        cols, paid, charge_row, rows = split_dual(checks, m)
        dual_supports = {sum(1 << i for i, j in enumerate(paid) if lam & cols[j])
                         for lam in kernel(cols, rows) if lam >> charge_row & 1}
        star_masks = [sum(1 << i for i in star) for star in incident]
        joins = [j for j in range(1 << m)
                 if all((j & star).bit_count() % 2 for star in star_masks)]
        assert dual_supports == set(joins)
        matchings = [j for j in joins if j.bit_count() == vertices//2]
        assert all((j & star).bit_count() == 1 for j in matchings for star in star_masks)
        # Exact upward closure of masks meeting every join, by subset zeta on the complement.
        contains_join = bytearray(1 << m)
        for j in joins:
            contains_join[j] = 1
        for k in range(m):
            bit = 1 << k
            for mask in range(1 << m):
                if mask & bit:
                    contains_join[mask] |= contains_join[mask ^ bit]
        primal_cases = set(range(1 << m)) if vertices == 4 else set(rng.sample(range(1 << m), 60))
        for mask in range(1 << m):
            feasible = not contains_join[mask ^ ((1 << m) - 1)]
            assert feasible == has_odd_component(vertices, edges, mask)
            if mask in primal_cases:
                assert feasible == numeric_completion(cols, paid, charge_row, rows, mask)
                numeric += 1
        for _ in range(24):
            weights = [rng.randrange(12) for _ in edges]
            unit = rng.randrange(1, 12)
            def value(j, w):
                return sum(x for i, x in enumerate(w) if j >> i & 1)
            direct = min(value(j, weights) for j in joins)
            assert metric_matching(vertices, edges, weights) == direct
            clipped = [min(unit, x) for x in weights]
            assert (direct >= unit) == (min(value(j, clipped) for j in joins) >= unit)
            metrics += 1
        if vertices == 4:
            weights = [int(0 not in e) for e in edges]
            assert metric_matching(vertices, edges, weights) == 0
            assert min(value(j, weights) for j in matchings) == 1
        total_joins += len(joins)
        total_matchings += len(matchings)
        total_masks += 1 << m
    return total_joins, total_matchings, total_masks, numeric, metrics


def check_css_gap():
    # The three linear functions on seven nonzero vectors span the simplex code.
    logical = (1 << 7)-1
    simplex = [sum(1 << i for i in range(7) if (i+1) >> j & 1) for j in range(3)]
    checks = [[i for i in range(7) if row >> i & 1] for row in simplex] + [list(range(8))]
    cols, paid, charge_row, rows = split_dual(checks, 7)
    charges = {sum(1 << i for i, j in enumerate(paid) if lam & cols[j])
               for lam in kernel(cols, rows) if lam >> charge_row & 1}
    dual_coset = {logical}
    for row in simplex:
        dual_coset.update([c ^ row for c in dual_coset])
    assert charges == dual_coset
    assert sorted(c.bit_count() for c in charges) == [3]*7+[7]
    words = []
    for mask in range(128):
        extends = numeric_completion(cols, paid, charge_row, rows, mask)
        assert extends == all(mask & c for c in charges) == any(mask & z == z for z in dual_coset)
        if extends:
            words.append(mask)
    assert min(w.bit_count() for w in words) == 3 > Fraction(7, 3)
    # Check the SA expectations under all pin patterns of cardinality at most two.
    localizations = 0
    for t in range(3):
        p = Fraction(1, 3-t)
        for k in range(t+1):
            for frozen in combinations(range(7), k):
                others = logical ^ sum(1 << i for i in frozen)
                for assignment in range(1 << k):
                    ones = sum(1 << i for j, i in enumerate(frozen) if assignment >> j & 1)
                    for c in charges:
                        assert (c & ones).bit_count() + p*(c & others).bit_count() >= 1
                        localizations += 1
    return len(charges), len(words), localizations


if __name__ == '__main__':
    print('mixed variables and clauses, 60 numerical branch restrictions, 8 full odd-port lifts', check_mixed())
    print('syndrome systems and expanded dual witnesses', check_separation())
    print('exact tuple marginals and local remainder tables', check_local_marginals())
    print('T-joins, perfect matchings, integral port masks, primal solves, weighted separations', check_blocker_face())
    print('seven-bit charges, feasible masks, SA conditional inequalities', check_css_gap())
