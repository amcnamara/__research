"""Construct supported LP and signed integer certificates after every record pin.

The input is a proper signed CNF. All indices in weights refer to recovered
literal names. Integer weights need not be nonnegative or share the LP values.
"""
from collections import Counter, defaultdict
from itertools import product

from recovering_prime_labels_from_partial_public_tables import (
    clean, digit, groups, partition, pins, reduce_rows,
)


def marginals(weights):
    ans = Counter()
    for row, k in weights.items():
        for x in row:
            ans[x] += k
    return {x: k for x, k in ans.items() if k}


class Table:
    """A complete addition table plus exactly one extra triple."""

    def __init__(self, p, scope, cells, excluded):
        self.p, self.scope = p, scope
        g = [cells[i] for i in scope]
        records = self.records = set(product(*g)) - excluded
        self.real = set(clean(p, records))
        self.extra, = records-self.real
        assert len(self.real) == p*p
        f = digit(p, g, self.real)
        assert f is not None
        for i in g[2]:
            f[i] = -f[i] % p
        self.digit = f
        self.orders = [sorted(group, key=f.get) for group in g]
        self.step = (f[self.extra[2]]-f[self.extra[0]]-f[self.extra[1]]) % p
        assert self.step
        self.by_pair = {}
        self.by_one = defaultdict(list)
        for r in self.real:
            a, b, c = r
            assert (f[a]+f[b]-f[c]) % p == 0
            for j, x in enumerate(r):
                y, z = r[(j+1) % 3], r[(j+2) % 3]
                assert (x, y) not in self.by_pair
                self.by_pair[x, y] = self.by_pair[y, x] = z
                self.by_one[x].append(r)
        assert len(self.by_pair) == 6*p*p
        self.full = self.lp()
        self.seen = set()
        self.incident = {x: self.lp(x) for x in self.by_one}

    def lp(self, letter=None):
        """Positive on every tuple used by the integer certificate. Divide by sum."""
        p = self.p
        if letter is not None:
            weights = dict.fromkeys(self.by_one[letter], 1)
            goal = {x: p if x == letter else 1 for g in self.orders
                    for x in g if letter not in g or x == letter}
            assert marginals(weights) == goal and sum(weights.values()) == p
            return weights
        weights = {r: 2*p+2-p*sum(x == y for x, y in zip(r, self.extra))
                   for r in self.real}
        weights[self.extra] = p*p
        assert min(weights.values()) > 0 and sum(weights.values()) == 2*p**3
        assert marginals(weights) == dict.fromkeys(self.by_one, 2*p*p)
        return weights

    def integral(self, target):
        """Marginals at any three requested point masses on an untouched table."""
        f, p, step = self.digit, self.p, self.step
        x, y, z = (f[v] for v in target)
        a, b, c = (f[v] for v in self.extra)
        left, right, end = self.orders

        def regular(i, j):
            return left[i], right[j], end[(i+j) % p]

        w = Counter({regular(x, y): 1})
        base = (a+b) % p
        t = (x+y) % p
        for _ in range((z-t)*pow(step, -1, p) % p):
            # Subtract the increment at base and add the one at t.
            w[self.extra] += 1
            w[regular(a, b)] -= 1
            w[regular(step, base)] -= 1
            w[regular(0, base)] += 1
            w[regular(step, t)] += 1
            w[regular(0, t)] -= 1
            t = (t+step) % p
        assert t == z and (base+step) % p == c
        assert w.keys() <= self.full.keys() and sum(w.values()) == 1
        assert marginals(w) == dict.fromkeys(target, 1)
        return w


def forest(tables, fixed):
    """Read the forest remaining at the boundary of a unary or table pin."""
    edges = defaultdict(list)
    touched = {}
    for t in tables:
        common = set(t.scope).intersection(fixed)
        if common:
            assert len(common) == 1 or common == fixed == set(t.scope)
            if len(common) == 1:
                i, = common
                u, v = sorted(set(t.scope)-common)
                edges[u].append((v, i, t))
                edges[v].append((u, i, t))
                touched[t.scope] = i
    seen, plans = set(), []
    for root in edges:
        if root in seen:
            continue
        order = []
        seen.add(root)
        stack = [(root, None)]
        while stack:
            x, last = stack.pop()
            for y, i, t in edges[x]:
                if last is t:
                    continue
                assert y not in seen, "conditional cycle"
                seen.add(y)
                order.append((x, y, i, t))
                stack.append((y, t))
        plans.append((root, order))
    return plans, touched


def all_pins(cells, tables):
    """Check all unary and constraint pins. Reuse identical unpinned tables."""
    trials, census = Counter(), Counter()
    defaults = [cell[0] for cell in cells]
    roots = {(i,): [(x,) for x in g] for i, g in enumerate(cells)}
    roots.update({t.scope: t.records for t in tables})
    for where, family in roots.items():
        plans, touching = forest(tables, set(where))
        census[len(where), len(touching), len(plans), max(len(e)+1 for _, e in plans)] += 1
        for point in family:
            chosen = defaults.copy()
            for i, x in zip(where, point):
                chosen[i] = x
            for _, edges in plans:
                for i, j, root, t in edges:
                    chosen[j] = t.by_pair[chosen[i], chosen[root]]
            for t in tables:
                i, j, k = t.scope
                target = chosen[i], chosen[j], chosen[k]
                if where == t.scope:
                    assert target == point and point in t.records
                elif t.scope in touching:
                    # The point mass is supported on the uniform conditional slice.
                    assert target in t.incident[chosen[touching[t.scope]]]
                elif target not in t.seen:
                    t.integral(target)
                    t.seen.add(target)
            trials[len(where)] += 1
    return dict(trials), dict(census), sum(len(t.seen) for t in tables)


def raw_records(rows, fixed, cells, complete, tables):
    """Count all signed Boolean records obtained from the local dictionaries."""
    by_cell = {}
    bits = {}
    for i, g in enumerate(cells):
        for x in complete[g[0]]:
            assert x not in by_cell
            by_cell[x] = i
            bits[x] = tuple(complete[a][x] for a in g)
    # One bit per surviving record, including the extra.
    flags = {}
    for t in tables:
        mask = defaultdict(int)
        for j, r in enumerate(t.records):
            for x in r:
                mask[x] |= 1 << j
        flags[t.scope] = mask
    hist = Counter()
    for row in rows:
        ids = {by_cell[abs(l)] for l in row if abs(l) not in fixed}
        if len(ids) == 3:
            # Each negative indicator literal is false on the recorded bitset.
            mask = flags[tuple(sorted(ids))]
            a, b, c = (mask[-l] for l in row)
            assert a & b & c == 0
            assert a & b and a & c and b & c
            assert a & ~(b | c) and b & ~(a | c) and c & ~(a | b)
            assert (a | b | c).bit_count() < len(cells[0])**2+1
            hist[7] += 1
        else:
            assert len(ids) <= 1
            records = {tuple(int((fixed[abs(l)] if abs(l) in fixed else bits[abs(l)][j])
                                 == (l > 0)) for l in row)
                       for j in range(len(cells[0]))}
            assert all(any(record) for record in records)
            hist[len(records)] += 1
    return dict(hist)


def small_grids(tables):
    """Find two partitions of the same nine sites, each of three rows."""
    index = defaultdict(list)
    scopes = {}
    for i, t in enumerate(tables):
        scopes[t.scope] = i
        for x in t.scope:
            index[x].append(i)
    for i, t in enumerate(tables):
        for other in product(*(index[x] for x in t.scope)):
            if min(other) <= i:
                continue
            rest = set(x for k in other for x in tables[k].scope)
            if len(rest) != 9:
                continue
            rest.difference_update(t.scope)
            for j in index[min(rest)]:
                if j <= i:
                    continue
                k = scopes.get(tuple(sorted(rest.difference(tables[j].scope))), -1)
                if k > i:
                    yield (i, j, k, *other)


def nine_letter_check(cells, tables):
    """Cheaper NO control. Allow even a full second plane through the extra."""
    from local_prime_equations_for_a_first_public_prism_pair import independent

    coordinates, alternatives = {}, []
    p = tables[0].p
    for t in tables:
        row = {}
        b = 0
        for j, i in enumerate(t.scope):
            g = cells[i]
            ref = coordinates.setdefault(i, {x: t.digit[x] for x in g})
            x, y = g[:2]
            a = (t.digit[y]-t.digit[x])*pow(ref[y]-ref[x], -1, p) % p
            shift = (t.digit[x]-a*ref[x]) % p
            assert all(t.digit[r] == (a*ref[r]+shift) % p for r in g)
            row[i+1] = a if j != 2 else p-a
            b += shift if j != 2 else -shift
        both = []
        for rhs in (0, t.step):
            f = dict(row)
            if (b+rhs) % p:
                f[0] = (b+rhs) % p
            both.append(f)
        alternatives.append(both)

    tested = failed = calls = 0
    for grid in small_grids(tables):
        tested += 1
        for masks in product(*(alternatives[k] for k in grid)):
            calls += 1
            if 0 not in independent((dict(r) for r in masks), p):
                break
        else:
            failed += 1
    return tested, failed, calls


def audit(rows):
    fixed, rest = reduce_rows(rows, pins(rows))
    p, cells, owner = groups(rest)
    complete, blocks = partition(rest, cells, owner)
    tables = [Table(p, k, cells, v) for k, v in blocks.items()]
    assert len(tables) == 2*len(cells)
    return (all_pins(cells, tables), raw_records(rows, fixed, cells, complete, tables),
            nine_letter_check(cells, tables))
