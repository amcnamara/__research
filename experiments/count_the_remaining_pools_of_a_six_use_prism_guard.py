"""Count and unrank six-use completions after conditioning on all route sites.

Use the signed reader for the inverse. No variable order or target order is
supplied. Each pool folds into a chain of paired sites with two seam pins.
"""

from collections import Counter
from itertools import product
from random import Random

from check_the_two_directed_cycles_of_a_mixed_prism_guard import (
    SixGuard, SignedPaths, change, narrow, one_variable, shuffle, sole, solutions,
)


class Strip:
    """One of four disjoint seam conditions, with last-two-column states."""

    def __init__(self, q, rows, seam):
        self.mass = 0
        d = len(q)//2
        pins = dict(zip((q[d-1], q[d]), seam))
        rows = narrow(rows, pins)
        if rows is None:
            return
        self.columns = [dict() for _ in range(len(q)-d)]
        pos = {}
        for i, v in enumerate(q):
            k = int(i >= d)
            j = i - k*d
            pos[v] = (j, k)
            self.columns[j][k] = v
        constraints = [[] for _ in self.columns]
        for row in rows:
            j = max(pos[abs(x)][0] for x in row)
            gates = [(j-pos[abs(x)][0], pos[abs(x)][1], int(x > 0)) for x in row]
            assert max(lag for lag, _, _ in gates) <= 2
            constraints[j].append(gates)
        self.moves = [{} for _ in self.columns]
        states = list(product(range(4), repeat=2))
        suffix = dict.fromkeys(states, 1)
        for j in reversed(range(len(self.columns))):
            sites = self.columns[j]
            legal = [w for w in range(4) if all(
                sites.get(k) not in pins and k in sites or
                (w >> k) & 1 == pins.get(sites.get(k), 0) for k in range(2))]
            for a, b in states:
                choices = []
                for w in legal:
                    triple = (w, b, a)
                    if all(any((triple[lag] >> k) & 1 == bit for lag, k, bit in gate)
                           for gate in constraints[j]):
                        choices.append((w, suffix[b, w]))
                self.moves[j][a, b] = choices
            suffix = {s: sum(weight for _, weight in opts)
                      for s, opts in self.moves[j].items()}
        self.mass = suffix[0, 0]

    def unrank(self, rank):
        if not 0 <= rank < self.mass:
            raise IndexError(rank)
        out = {}
        a = b = 0
        for j, transitions in enumerate(self.moves):
            for w, count in transitions[a, b]:
                if rank < count:
                    out.update({v: (w >> k) & 1 for k, v in self.columns[j].items()})
                    a, b = b, w
                    break
                rank -= count
            else:
                raise AssertionError('lost suffix')
        return out


class Pool:
    def __init__(self, q, rows):
        self.strips = [Strip(q, rows, pair) for pair in product(range(2), repeat=2)]
        self.mass = sum(s.mass for s in self.strips)

    def unrank(self, rank):
        for s in self.strips:
            if rank < s.mass:
                return s.unrank(rank)
            rank -= s.mass
        raise IndexError(rank)


class ActiveFiber:
    """All active completions of a fixed V. Includes the four lock choices."""

    def __init__(self, parsed, values):
        if set(values) != parsed.core or not set(values.values()) <= {0, 1}:
            raise ValueError('supply exactly the route site bits')
        self.mass = 0
        self.fixed = dict(values)
        for bit, side in enumerate(zip(*parsed.rails)):
            self.fixed.update(dict.fromkeys(side, bit))
        self.options = [dict(zip(parsed.prefix, bits)) for bits in parsed.prefixes()
                        if bits[:2] == (1, 0)]
        assert len(self.options) == 4
        rows = narrow(parsed.rows, self.fixed | self.options[0])
        assert all(narrow(parsed.rows, self.fixed | opts) == rows for opts in self.options)
        if rows is None:
            return
        local = [[], []]
        bags = list(map(set, parsed.pools))
        for row in rows:
            local[sole(k for k, bag in enumerate(bags) if set(map(abs, row)) <= bag)].append(row)
        self.sides = [Pool(q, part) for q, part in zip(parsed.pools, local, strict=True)]
        self.mass = 4*self.sides[0].mass*self.sides[1].mass

    def unrank(self, i):
        if not 0 <= i < self.mass:
            raise IndexError(i)
        i, j = divmod(i, 4)
        result = self.fixed | self.options[j]
        for side in self.sides:
            i, j = divmod(i, side.mass)
            result.update(side.unrank(j))
        assert i == 0
        return result

    def draw(self, rng):
        if self.mass == 0:
            raise ValueError('empty active fiber')
        return self.unrank(rng.randrange(self.mass))


def small(rows, expected, seed, stats):
    parsed = SignedPaths(shuffle(rows, seed)[0])
    core = sorted(parsed.core)
    # Complete signed rows and enumerate every finite rank by two different methods.
    bags = {}
    pack = lambda w: sum(x << (v-1) for v, x in w.items())
    for pattern in parsed.prefixes():
        if pattern[:2] == (1, 0):
            fixed = dict(zip(parsed.prefix, pattern))
            for assignment in solutions(narrow(parsed.rows, fixed), parsed.names-set(fixed)):
                key = tuple(assignment[v] for v in core)
                bags.setdefault(key, set()).add(pack(assignment | fixed))
    assert sum(map(len, bags.values())) == expected-2
    for key, reference in bags.items():
        values = dict(zip(core, key))
        family = ActiveFiber(parsed, values)
        assert family.mass == len(reference)
        for rank in range(family.mass):
            reference.remove(pack(family.unrank(rank)))
        assert not reference
        wrong = dict(values)
        wrong[parsed.starts[0]] = 1
        assert ActiveFiber(parsed, wrong).mass == 0
        stats.update(fibers=1, wrong=1, unranked=family.mass)


def growing(n, ternary):
    """Construct a core directly by sending all red vertices down the red exit."""
    rng = Random(681739+n)
    f = tuple((i,)*(3 if ternary else 1) for i in range(1, n+1))
    rows = SixGuard.compile(n, f).clauses
    parsed = SignedPaths(shuffle(rows, 1007+n)[0])
    ways = []
    for k in (0, 1):
        graph = parsed.routes[k]
        totals = {parsed.pools[k][0]: 1}
        while len(totals) <= len(graph):
            done = {v: sum(totals[u] for u in nbrs)
                    for v, nbrs in graph.items() if v not in totals and nbrs <= totals.keys()}
            assert done
            totals.update(done)
        ways.append(totals[parsed.starts[k]])
    assert ways == [2**n, (3 if ternary else 1)**n]
    # Blue takes every available path that avoids the red vertices.
    blue = {parsed.pools[0][0]}
    while True:
        more = {v for v, tail in parsed.routes[0].items()
                if tail & blue and v not in parsed.routes[1]} - blue
        if not more:
            break
        blue.update(more)
    assert parsed.starts[0] in blue
    values = {v: int(v not in blue) for v in parsed.core}
    fiber = ActiveFiber(parsed, values)
    assert fiber.mass > 0
    selected = (0, 1, 2, 3, fiber.mass//2, fiber.mass-1)
    for word in [*(fiber.unrank(i) for i in selected), fiber.draw(rng)]:
        assert set(word) == parsed.names
        assert all(any(word[abs(x)] == (x > 0) for x in c) for c in parsed.rows)
    print('variables, width, names, pool, bits of active count',
          n, len(f[0]), len(parsed.names), len(parsed.pools[0]), fiber.mass.bit_length(),
          flush=True)


def main():
    stats = Counter()
    compiled = lambda f: SixGuard.compile(1, f).clauses
    cases = [(one_variable(False).clauses, 98), (compiled(((1,), (1,))), 1010),
             (compiled(((1, 1, 1),)), 9842), (compiled(((1, 1, -1), (-1,))), 6806)]
    first = compiled(((1, -1, 1), (-1,)))
    for a, b in product(range(2), repeat=2):
        cases.append((change(first, a, b), 2+4*(63 if a else 78)*(27 if b else 36)))
    for j, (rows, expected) in enumerate(cases):
        small(rows, expected, 318291+j, stats)
    print('Small independent signed checks', sorted(stats.items()), flush=True)
    # Check every filler pair for both pool parities, including the seam.
    for t in range(10, 1001):
        q = sorted(list(range(t))*2 + [0, 1])
        for x, y in zip(q[:t+1], q[t+1:], strict=True):
            d = t//2
            assert x < d and (y == d-1 or (y >= d and abs(y-d-x) <= 1))
            stats.update(pairs=1)
    print('Pair comparisons', stats['pairs'])
    for n in (1, 7, 31, 64):
        for ternary in (False, True):
            growing(n, ternary)


if __name__ == '__main__':
    main()
