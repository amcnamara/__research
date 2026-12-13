"""Read both directed paths and test multiplicity using only emitted signed rows.

No head list, path dictionary, assignment encoder or witness decoder is
passed to the reader. The two small selector families use different DAGs.
"""
from collections import Counter
from itertools import chain, product
from os import environ
from pathlib import Path
from random import Random
from subprocess import DEVNULL, run
from tempfile import TemporaryDirectory

from check_three_inversions_for_optional_joint_certificates import verify_positive_lrat
from packed_names_for_both_paths_on_the_six_regular_guard import one_variable
from two_directed_choices_at_a_six_regular_mixed_prism_guard import SixGuard


def sole(values):
    x, = values
    return x


def narrow(rows, values):
    out = []
    for row in rows:
        if any(values.get(abs(x)) == (x > 0) for x in row):
            continue
        keep = tuple(x for x in row if abs(x) not in values)
        if not keep:
            return None
        out.append(keep)
    return out


def solutions(rows, names):
    """Exhaust all completions, including free bits, by unit restrictions."""
    if rows is None:
        return
    if not rows:
        for bits in product((0, 1), repeat=len(names)):
            yield dict(zip(names, bits, strict=True))
        return
    units = {abs(c[0]): int(c[0] > 0) for c in rows if len(c) == 1}
    if units:
        cases = (units,)
    else:
        at = Counter(abs(x) for row in rows for x in row)
        v = max(at, key=at.get)
        cases = ({v: 0}, {v: 1})
    for fix in cases:
        assert set(fix) <= names
        for tail in solutions(narrow(rows, fix), names-set(fix)):
            yield fix | tail


class SignedPaths:
    """Read the two cycles, both rail sequences, exits and surviving paths."""

    def __init__(self, rows):
        self.rows = rows
        frequency = Counter(abs(x) for row in rows for x in row)
        self.names = set(frequency)
        assert set(frequency.values()) == {6}
        scopes = {frozenset(map(abs, r)) for r in rows}
        assert len(scopes) == len(rows) and all(len(r) == 3 for r in scopes)
        live = {min(self.names)}
        while True:
            old = len(live)
            for r in scopes:
                if live & r:
                    live.update(r)
            if old == len(live):
                break
        assert live == self.names

        self.g = ({}, {})
        reverse = ({}, {})
        for row in rows:
            pos = sum(x > 0 for x in row)
            assert len(row) == 3 and pos in (1, 2)
            b = pos-1
            head = sole(abs(x) for x in row if (x > 0) != b)
            pair = frozenset(abs(x) for x in row if abs(x) != head)
            assert head not in self.g[b]
            self.g[b][head] = pair
            reverse[b].setdefault(pair, []).append(head)
        blue, red = self.g
        assert set(blue) == set(red) == self.names

        def two_cycle(graph):
            return sole({frozenset((x, y)) for x, nbrs in graph.items()
                         for y in nbrs if x in graph[y]})

        left, right = two_cycle(blue), two_cycle(red)
        y = sole(left & right)
        x, z = sole(right-left), sole(left-right)
        a = sole(red[x]-{y})
        b = sole(blue[a]-{z})
        self.lock = (a, b, x, y, z)
        c, d = sole(red[y]-{x}), sole(blue[y]-{z})
        assert len(set((*self.lock, c, d))) == 7
        assert all(self.g[k][u] <= {*self.lock, c, d}
                   for k in range(2) for u in self.lock)
        self.rails = []
        while d in red[c] and c in blue[d]:
            assert (d, c) not in self.rails
            self.rails.append((d, c))
            d, c = sole(blue[d]-{c}), sole(red[c]-{d})
        self.starts = (d, c)
        width = len(self.rails)-3
        t, rem = divmod(len(self.names)-5-2*len(self.rails)-width, 2)
        assert t >= 3 and rem == 0 and width > 0
        self.pools = []
        for k in (0, 1):
            last = sole(reverse[k][frozenset((a, b))])
            penult = sole(reverse[k][frozenset((last, a if k else b))])
            q = [last, penult]
            while len(q) < t:
                q.append(sole(reverse[k][frozenset(q[-2:])]))
            self.pools.append(tuple(reversed(q)))
        self.core = (self.names-set(self.lock)-set(chain(*self.rails))-set(chain(*self.pools)))
        assert len(self.core) == width and set(self.starts) < self.core
        self.routes = [self.trace(k) for k in (0, 1)]
        self.prefix = (*self.lock, self.rails[0][1], self.rails[0][0])
        # All other names must descend to the public terminals in each color.
        for graph in self.g:
            done = {a, b}
            pending = self.names-set(self.lock)
            while pending:
                layer = {v for v in pending if graph[v] <= done}
                assert layer
                done |= layer
                pending -= layer

    def trace(self, k):
        graph = self.g[k]
        blocked = {pair[1-k] for pair in self.rails}
        todo = [self.starts[k]]
        route = {}
        while todo:
            v = todo.pop()
            if v in route:
                continue
            assert v in self.core
            tail = graph[v]-blocked
            assert tail and tail <= self.core | {self.pools[k][0]}
            route[v] = tail
            todo.extend(tail & self.core)
        assert sum(self.pools[k][0] in tail for tail in route.values()) == 1
        return route

    def paths(self, k):
        """Only for small DAGs. Each path includes its entrance and first pool site."""
        def visit(v, path):
            assert v not in path
            if v == self.pools[k][0]:
                yield path+(v,)
                return
            for u in sorted(self.routes[k][v]):
                yield from visit(u, path+(v,))

        return tuple(visit(self.starts[k], ()))

    def prefixes(self):
        local = [r for r in self.rows if all(abs(x) in self.prefix for x in r)]
        assert len(local) == 10
        return [v for v in product((0, 1), repeat=7)
                if narrow(local, dict(zip(self.prefix, v))) is not None]

    def multiplicity(self, allowed):
        """Sum a product of two pool counts at each fixed core, without walk weights."""
        # Pins outside the core are verified independently by the direct enumeration.
        fixed = dict(zip(self.prefix, (1, 0, 0, 0, 1, 1, 0)))
        for b, pair in enumerate(zip(*self.rails)):
            fixed.update(dict.fromkeys(pair, b))
        rest = narrow(self.rows, fixed)
        if rest is None:
            return Counter(), []
        keep = [c for c in rest if all(abs(x) in self.core for x in c)]
        hist = Counter()
        factors = []
        for w in solutions(keep, self.core):
            halves = narrow(rest, w)
            if halves is None:
                continue
            pools = [set(bag) for bag in self.pools]
            assigned = [[], []]
            for c in halves:
                owner = sole(k for k in range(2) if set(map(abs, c)) <= pools[k])
                assigned[owner].append(c)
            masses = [sum(1 for _ in solutions(part, bag))
                      for part, bag in zip(assigned, pools, strict=True)]
            ways = masses[0]*masses[1]
            if ways:
                active = tuple(j for j, pair in enumerate(allowed)
                               if all(w[v] == k for k, path in enumerate(pair)
                                      for v in path[:-1]))
                assert active
                hist[active] += 4*ways
                factors.append((w, masses))
        return hist, factors

    def complete(self, allowed):
        """A separate exhaustive search of all signed rows with only seven-bit branching."""
        counts = Counter()
        locks = Counter()
        totals = Counter()
        for bits in self.prefixes():
            fixed = dict(zip(self.prefix, bits))
            for w in solutions(narrow(self.rows, fixed), self.names-set(fixed)):
                full = fixed | w
                assert all(any(full[abs(x)] == (x > 0) for x in c) for c in self.rows)
                locks[bits] += 1
                ab = bits[:2]
                totals[ab] += 1
                if len(set(full.values())) == 1:
                    continue
                assert ab == (1, 0)
                assert all(full[u] == 0 and full[v] == 1 for u, v in self.rails)
                active = tuple(j for j, pair in enumerate(allowed)
                               if all(full[v] == k for k, path in enumerate(pair) for v in path))
                assert active
                counts[active] += 1
        assert totals == Counter({(0, 0): 1, (1, 1): 1, (1, 0): counts.total()})
        assert set(locks) == {(0,)*7, (1,)*7} | (
            {(1, 0, *x, 1, 0) for x in [(0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 1)]}
            if counts else set())
        assert all(locks[t]*4 == counts.total() for t in locks if t[0] != t[1])
        return counts


def exclusion(rows, extra):
    """Check, with no assignments supplied, that the indicated escape is impossible."""
    n = len(rows)//2
    db = [*rows, tuple(range(1, n+1)), tuple(range(-1, -n-1, -1)), *extra]
    solver = environ.get('CADICAL', Path.home()/'.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical')
    with TemporaryDirectory() as work:
        inp, proof = Path(work)/'input.cnf', Path(work)/'proof.lrat'
        inp.write_text(f'p cnf {n} {len(db)}\n'+''.join(' '.join(map(str, c))+' 0\n' for c in db))
        status = run([solver, '--plain', '-q', '--lrat', '--no-binary', inp, proof],
                     stdout=DEVNULL)
        assert status.returncode == 20
        with proof.open() as lines:
            return verify_positive_lrat(db, lines)


def shuffle(rows, seed):
    rng = Random(seed)
    order = [0, *rng.sample(range(1, len(rows)//2+1), len(rows)//2)]
    printed = [tuple(rng.sample([order[abs(x)]*(1 if x > 0 else -1) for x in c], 3))
               for c in rows]
    rng.shuffle(printed)
    return printed, order


def check(rows, expected, disjoint, seed, totals):
    emitted, key = shuffle(rows, seed)
    parsed = SignedPaths(emitted)
    paths = [parsed.paths(k) for k in (0, 1)]
    pairs = [(x, y) for x, y in product(*paths) if not set(x).intersection(y)]
    assert len(pairs) == disjoint
    actual = parsed.complete(pairs)
    by_core, factors = parsed.multiplicity(pairs)
    assert actual == by_core and actual.total()+2 == expected
    a, b = parsed.lock[:2]
    assert parsed.prefix == tuple(key[1:8])
    forbidden = [tuple((*x, *(-v for v in y))) for x, y in pairs]
    for extra in [[(-a, b)], forbidden]:
        added, hints = exclusion(emitted, extra)
        totals.update(proofs=1, additions=added, hints=hints)
    histogram = Counter()
    for active, count in actual.items():
        histogram[len(active)] += count
    print('Names, paths, disjoint pairs, full count, multiplicities', len(key)-1,
          tuple(map(len, paths)), len(pairs), expected, dict(sorted(histogram.items())),
          'pool factors', sorted(t for _, t in factors), flush=True)
    return histogram, sorted(t for _, t in factors)


def rename(x):
    return (1 if x > 0 else -1)*{45: 46, 46: 45}.get(abs(x), abs(x))


def change(rows, left, right):
    heads = ({-65, -66} if left else set()) | ({88, 89} if right else set())
    return tuple(tuple(map(rename, c)) if heads.intersection(c) and {45, 46}.intersection(map(abs, c))
                 else c for c in rows)


def matched(rows, different):
    a, b = SignedPaths(rows), SignedPaths(different)
    assert a.rails == b.rails and a.pools == b.pools and a.lock == b.lock
    assert all({rename(i): frozenset(map(rename, f)) for i, f in a.routes[k].items()}
               == b.routes[k] for k in range(2))
    assert a.starts == b.starts
    swapped = {tuple(sorted(map(rename, c))) for c in different}
    both = {tuple(sorted(c)) for c in change(rows, True, True)}
    assert len(swapped-both) == len(both-swapped) == 4
    # Every difference that remains is a blocker with a forced opposite color.
    both_program = SignedPaths(tuple(both))
    other_program = SignedPaths(tuple(swapped))
    for k in (0, 1):
        for i in a.names:
            old, new = both_program.g[k][i], other_program.g[k][i]
            if old != new:
                assert i in (45, 46)
                assert old ^ new <= {p[1-k] for p in a.rails}


def main():
    compiled = lambda f: SixGuard.compile(1, f).clauses
    cases = [(one_variable(False).clauses, 98, 1), (one_variable(True).clauses, 2, 0),
             (compiled(((1,), (1,))), 1010, 1), (compiled(((1,), (-1,))), 2, 0),
             (compiled(((1, 1, 1),)), 9842, 3), (compiled(((1, 1), (-1,))), 2, 0),
             (compiled(((1, 1, 1), (-1,))), 2, 0)]
    totals = Counter()
    for i, (rows, count, disjoint) in enumerate(cases):
        h, _ = check(rows, count, disjoint, 41035+i, totals)
        if i == 4:
            assert h == {1: 8352, 2: 864, 3: 624}
    first = compiled(((1, -1, 1), (-1,)))
    second = compiled(((1, 1, -1), (-1,)))
    matched(first, second)
    for i, (x, y) in enumerate(product((False, True), repeat=2)):
        weights = [63 if x else 78, 27 if y else 36]
        _, factors = check(change(first, x, y), 2+4*weights[0]*weights[1], 1, 19121+i, totals)
        assert factors == [weights]
    _, factors = check(second, 6806, 1, 77771, totals)
    assert factors == [[63, 27]]
    print('Direct rejection certificates', sorted(totals.items()))


if __name__ == '__main__':
    main()
