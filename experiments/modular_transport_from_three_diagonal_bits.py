"""Use only diagonal truth tables of arity at most three.

Bit names are nonnegative integers. -1 denotes the constant one.
Equations are lists of signed bits with repetitions allowed. No variables
for unobserved monomials, vertices or edges enter the linear system.
"""
from collections import defaultdict, deque
from itertools import combinations, product
from functools import lru_cache


class EmptyTable(Exception):
    pass


def record(tables, sites, patterns):
    assert len(set(sites)) == len(sites) <= 3 and min(sites) >= 0
    order = sorted(range(len(sites)), key=sites.__getitem__)
    scope = tuple(sites[j] for j in order)
    good = {tuple(v[j] for j in order) for v in patterns}
    if scope in tables:
        good.intersection_update(tables[scope])
    if not good:
        raise EmptyTable
    tables[scope] = good


@lru_cache(maxsize=4096)
def advance(good, partial):
    viable = [v for v in good if all(a == -1 or a == b
                                    for a, b in zip(partial, v))]
    if not viable:
        raise EmptyTable
    return tuple((j, b) for j, b in enumerate(viable[0])
                 if partial[j] == -1 and all(v[j] == b for v in viable))


class Implications:
    def __init__(self, tables):
        self.tables = {s: tuple(g) for s, g in tables.items()}
        self.at = defaultdict(list)
        for sites in tables:
            for i in sites:
                self.at[i].append(sites)

    def run(self, pins=None, cap=None):
        bits = {} if pins is None else dict(pins)
        active = deque(self.tables if pins is None else
                       (s for i in pins for s in self.at[i]))
        while active:
            s = active.popleft()
            partial = tuple(bits.get(i, -1) for i in s)
            for j, bit in advance(self.tables[s], partial):
                i = s[j]
                bits[i] = bit
                if cap is None or len(self.at[i]) <= cap:
                    active.extend(self.at[i])
        return bits


def reduce_tables(tables):
    """Propagate, then join all restrictions on subsets of each scope."""
    fixed = {}
    while True:
        new = Implications(tables).run()
        fixed.update(new)
        base = {}
        for s, good in tables.items():
            free = [i for i, x in enumerate(s) if x not in new]
            if free:
                record(base, tuple(s[i] for i in free),
                       (tuple(v[i] for i in free) for v in good
                        if all(new.get(i, z) == z for i, z in zip(s, v))))
        change = False
        for s, g in base.items():
            if len(s) == 3:
                for a, b in combinations(range(3), 2):
                    sub = base.get((s[a], s[b]))
                    if sub is not None:
                        g = {v for v in g if (v[a], v[b]) in sub}
                if not g:
                    raise EmptyTable
                change |= len(g) != len(base[s])
                base[s] = g
        tables = base
        if not change and not new:
            return tables, fixed


def collect(tables, shorten=False):
    """Return three consecutive blocks: equalities, partitions, transports.

    shorten discards previously fixed coordinates in gate discovery.
    It also skips requeuing more than 256 scopes at once inside an
    implication check, giving a weaker certificate on large examples.
    """
    simple, fixed = reduce_tables(tables)
    implications = Implications(simple)
    equalities = [((i,), (-1,)*z) for i, z in fixed.items()]
    implied = {}
    impossible = set()
    for i in implications.at:
        try:
            implied[i] = {j for j, z in implications.run({i: 1}, 256 if shorten else None).items() if z}
        except EmptyTable:
            impossible.add(i)
            equalities.append(((i,), ()))
    for i, yes in implied.items():
        for j in yes:
            if j in impossible:
                equalities.append(((i,), ()))
            elif i < j and i in implied[j]:
                equalities.append(((i,), (j,)))

    # If i has been fixed to one, an implication from i follows from
    # ordinary propagation. Keep the original scopes for gate discovery.
    if not shorten:
        for s in tables:
            free = tuple(i for i in s if i not in fixed)
            if len(free) == len(s):
                continue
            simple[s] = {v for v in tables[s]
                         if all(fixed.get(i, z) == z for i, z in zip(s, v))
                         and (not free or tuple(z for i, z in zip(s, v)
                                                if i in free) in simple[free])}
            if not simple[s]:
                raise EmptyTable

    groups = set()
    splits = defaultdict(set)
    gate = defaultdict(dict)
    for s, good in simple.items():
        if all(sum(v) == 1 for v in good):
            groups.add(s)
        if len(s) != 3:
            continue
        for i, z in enumerate(s):
            a, b = s[i-2], s[i-1]
            if all(v[i] == v[i-2]+v[i-1] for v in good):
                splits[z].add((a, b))
            if all(v[i] == v[i-2]*v[i-1] for v in good):
                if b in gate[a]:
                    equalities.append(((z,), (gate[a][b],)))
                gate[a][b] = gate[b][a] = z

    # Include short disjoint unions represented by intermediate gates.
    for k in range(1, 5):
        for s in [s for s in groups if len(s) == k]:
            for i in s:
                for a, b in splits.get(i, ()):
                    if a not in s and b not in s:
                        groups.add(tuple(sorted((set(s)-{i}) | {a, b})))
    partitions = [(s, (-1,)) for s in sorted(groups)]
    lifted = []
    for s, _ in partitions:
        for x in set.intersection(*(set(gate[i]) for i in s)):
            lifted.append((tuple(gate[i][x] for i in s), (x,)))
    return equalities, partitions, lifted


def eliminate(rows, prime):
    """Rank before the first unit row. The caller supplies a prime."""
    basis = {}
    for left, right in rows:
        r = {}
        for cols, c in ((left, 1), (right, -1)):
            for i in cols:
                r[i] = (r.get(i, 0)+c) % prime
        while True:
            i = max((j for j, z in r.items() if z), default=None)
            if i is None:
                break
            if i == -1:
                return False, len(basis)
            if i not in basis:
                u = pow(r[i], -1, prime)
                basis[i] = {j: u*z % prime for j, z in r.items() if z}
                break
            c = r[i]
            for j, z in basis[i].items():
                r[j] = (r.get(j, 0)-c*z) % prime
    return True, len(basis)


def test_marker(tensor, marker, bit, primes=(3, 5)):
    """Same input contract as the earlier post-layout real screen."""
    from global_moment_test_for_a_prescribed_cubic_syndrome import pin_tests
    tables = pin_tests(tensor, marker, bit)
    if tables is None:
        return False
    try:
        e, p, l = collect(tables)
    except EmptyTable:
        return False
    return all(eliminate(e+p+l, q)[0] for q in primes)


def trial_order(tables):
    """Try the busiest exclusive pairs first, then every remaining bit."""
    from collections import Counter
    residual, _ = reduce_tables(tables)
    count = Counter(i for s in residual for i in s)
    pairs = sorted((-(count[s[0]]+count[s[1]]), s) for s, g in residual.items()
                   if len(s) == 2 and set(g) == {(1, 0), (0, 1)})
    seen = set()
    for price, s in pairs:
        for i in s:
            if i not in seen:
                yield i, -price
                seen.add(i)
    for i in sorted({i for s in tables for i in s}-seen):
        yield i, 0


def one_split(tables, primes=(3, 5), *, shorten=False):
    """Reject only for a sound unit in both branches of the same split.

    Input is the trial marker's tables. An empty list indicates that
    local propagation already rejected. None means inconclusive.
    """
    try:
        for i, price in trial_order(tables):
            both = []
            for bit in (0, 1):
                try:
                    trial = tables.copy()
                    record(trial, (i,), [(bit,)])
                    e, a, l = collect(trial, shorten=shorten)
                    for q in primes:
                        ok, rank = eliminate(e+a+l, q)
                        if not ok:
                            both.append((bit, q, rank))
                            break
                    else:
                        break
                except EmptyTable:
                    both.append((bit, None, 0))
            if len(both) == 2:
                return i, price, both
    except EmptyTable:
        return []
    return None
