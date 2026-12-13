"""Recover the columns and both capacities without prefix positions.

The input is the same untyped table dictionary as for the field reader.
A supplied signed support consists of (zero-based label, desired bit)
pairs. No individual token, implication, row order or placement is given.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product

from modular_transport_from_three_diagonal_bits import EmptyTable, Implications, reduce_tables
from two_real_capacities_on_numbered_token_rows import Interval, literals


def reachable(arcs, i):
    seen = {i}
    queue = [i]
    for x in queue:
        for y in arcs.get(x, ()):
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return seen


class Span:
    """Exact equations on the marginals. Label -1 stands for the constant."""

    def __init__(self):
        self.rows = {}

    def reduce(self, equation):
        a = dict(equation)
        while a:
            lead = max(a)
            if lead not in self.rows:
                break
            scale = a[lead]
            for i, v in self.rows[lead].items():
                x = a.get(i, 0) - scale*v
                if x:
                    a[i] = x
                else:
                    a.pop(i, None)
        return a

    def add(self, equation):
        row = self.reduce(equation)
        if row:
            lead = max(row)
            if lead == -1:
                raise EmptyTable
            self.rows[lead] = {i: Fraction(v, row[lead]) for i, v in row.items()}

    def unit(self, indices):
        row = dict.fromkeys(indices, 1)
        row[-1] = -1
        return not self.reduce(row)


def implications_and_sums(g):
    arcs = defaultdict(set)
    equations = Span()
    for ids, good in g.items():
        if len(ids) == 2:
            i, j = ids
            for a, b in product((0, 1), repeat=2):
                if (a, b) not in good:
                    arcs[2*i+a].add(2*j+1-b)
                    arcs[2*j+b].add(2*i+1-a)
            if all(a+b == 1 for a, b in good):
                equations.add({i: 1, j: 1, -1: -1})
            if all(a == b for a, b in good):
                equations.add({i: 1, j: -1})
        if len(ids) == 3:
            for j, z in enumerate(ids):
                if all(sum(v) == 2*v[j] for v in good):
                    equations.add({i: -1 if i == z else 1 for i in ids})
    return arcs, equations


def scopes(arcs, g, sites):
    forced = defaultdict(set)
    for i, (x, bit) in enumerate(sites):
        for s in (0, 1):
            target = bit if s else 1-bit
            # By contraposition, u implies the site if its opposite
            # forces u false. The forward indicator has literal 2*u+1.
            for y in reachable(arcs, 2*x+1-target):
                if not y % 2:
                    forced[y//2].add((s, i))
    avoid = {x for x, _ in sites}
    propagate = Implications(g)
    active = {}
    for u, labels in forced.items():
        if u in avoid or len(labels) != 1:
            continue
        try:
            propagate.run({u: 1})
        except EmptyTable:
            continue
        active[u], = labels
    return active


def conflict_rows(arcs, active, equations, n, stats):
    adj = defaultdict(set)
    equal = {}
    for u, (sign, i) in active.items():
        hits = reachable(arcs, 2*u+1)
        equal[u] = set()
        for x in hits:
            v = x//2
            if v not in active:
                continue
            if x % 2:
                if active[v] == (sign, i):
                    equal[u].add(v)
            elif active[v][0] == sign and active[v][1] != i:
                adj[u].add(v)
                adj[v].add(u)
    stats.update(candidates=len(active), incident=len(adj),
                 conflicts=sum(map(len, adj.values()))//2)
    picked = [[], []]
    used = set()
    for u in sorted(adj):
        if u in used:
            continue
        component = reachable(adj, u)
        used |= component
        sign, _ = active[u]
        groups = defaultdict(list)
        for v in component:
            groups[active[v][1]].append(v)
        if len(groups) != n:
            continue
        token = []
        for i in range(n):
            candidates = set(groups[i])
            for v in groups[i]:
                candidates.intersection_update(equal[v])
            if not candidates:
                return None
            z = min(candidates)
            for v in groups[i]:
                if z != v and v in equal[z]:
                    equations.add({v: 1, z: -1})
            token.append(z)
        picked[sign].append(tuple(token))
    stats['counts'] = tuple(map(len, picked))
    return picked


def recover(tables, support, L, stats=None):
    """Return the verified interval and recovered leaf lists, or None.

    Empty prefix fields mean that unit masses were proved by rational
    elimination. The resulting Interval is for directions and bounds.
    """
    sites = literals(support)
    n = len(sites)
    if (n < 2 or len({x for x, _ in sites}) != n or
            any(not 0 <= x < L or b not in (0, 1) for x, b in sites)):
        return None
    stats = {} if stats is None else stats
    try:
        g, _ = reduce_tables(tables)
        arcs, equations = implications_and_sums(g)
        active = scopes(arcs, g, sites)
        tokens = conflict_rows(arcs, active, equations, n, stats)
    except EmptyTable:
        return None
    if tokens is None or len(tokens[0]) != len(tokens[1]) or not tokens[0]:
        return None
    if 2*len(tokens[0]) > n:
        return None
    selected = set()
    for s, side in enumerate(tokens):
        for token in side:
            if not equations.unit(token):
                stats['failure'] = 'unit mass'
                return None
            for i, u in enumerate(token):
                if u in selected or not 0 <= u < L or active[u] != (s, i):
                    return None
                selected.add(u)
        for i in range(n):
            for a, t in enumerate(side):
                hits = reachable(arcs, 2*t[i]+1)
                if any(2*other[i] not in hits for other in side[a+1:]):
                    stats['failure'] = 'column exclusion'
                    return None
    proof = Interval(sites, tuple(tuple((t, ()) for t in side) for side in tokens), L)
    return proof if max(proof.errors) < 1 else None


def orientations(tables, ids, stats=None):
    """Propose signed tuples up to whole complement. No presumed polarity.

    Every candidate still needs BOTH the real range and the field tests.
    """
    ids = tuple(ids)
    if len(ids) < 2 or len(set(ids)) != len(ids) or min(ids) < 0:
        return ()
    try:
        g, _ = reduce_tables(tables)
        arcs, _ = implications_and_sums(g)
        active = scopes(arcs, g, literals(ids))
    except EmptyTable:
        return ()
    adj = defaultdict(set)
    for u, (_, i) in active.items():
        for x in reachable(arcs, 2*u+1):
            v = x//2
            if x % 2 == 0 and v in active and active[v][1] != i:
                adj[u].add(v)
                adj[v].add(u)
    used, proposals = set(), set()
    kept = total = 0
    for u in sorted(adj):
        if u in used:
            continue
        group = reachable(adj, u)
        used |= group
        total += 1
        signs = defaultdict(set)
        for v in group:
            b, i = active[v]
            signs[i].add(b)
        if len(signs) != len(ids) or any(len(s) != 1 for s in signs.values()):
            continue
        kept += 1
        flip = int(0 in signs[0])
        proposals.add(tuple((x, next(iter(signs[i])) ^ flip) for i, x in enumerate(ids)))
    if stats is not None:
        stats.update(components=total, covering=kept, distinct=len(proposals))
    return tuple(sorted(proposals))
