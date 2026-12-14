"""Check the perfect-matching transfer and the reverse slot certificate."""

from itertools import product, combinations
from random import Random

from one_guard_readouts_by_binary_group_products import accepts
from unary_chains_with_disjoint_quadratic_readouts import (
    Chains, values, unary_paths, pair_contributions)


def check_chains():
    yes = full = sparse = count = mismatches = 0
    for colors in (2, 3):
        pairs = list(combinations(range(colors), 2))
        edges = list(product(range(2), repeat=2))
        for mask in range(1 << (4*len(pairs))):
            allowed = {p: [e for j, e in enumerate(edges) if mask >> (4*h+j) & 1]
                       for h, p in enumerate(pairs)}
            g = Chains([2]*colors, allowed)
            assert len(g.tests) == colors+len(pairs)
            assert all(m.bit_count() <= 1 and (not m or b == 0) for m, b in g.guards)
            for i, positions in enumerate(g.positions):
                for t in range(len(positions)+1):
                    x = sum(1 << u for u in positions[:t])
                    assert accepts(g.guards, [], x)
                    assert values(g.tests[:colors], x) == (1 << i if t in g.stops[i] else 0)
            solutions = set()
            for z in product(range(2), repeat=colors):
                x = g.encode(z)
                assert accepts(g.guards, [], x)
                v = values(g.tests, x)
                for h, (i, j) in enumerate(pairs):
                    assert ((v >> (colors+h)) & 1) == int((z[i], z[j]) in allowed[i, j])
                if v+1 == 1 << len(g.tests):
                    solutions.add(x)
                    assert g.decode(x) == z
                    y, _ = pair_contributions(g.guards, lambda w: values(g.tests, w), x, len(g.tests))
                    assert y == x
            if colors == 2 or mask % 137 == 0:
                actual = set()
                for z in product(*(range(len(s)+1) for s in g.positions)):
                    x = g.at(z)
                    if values(g.tests, x)+1 == 1 << len(g.tests):
                        actual.add(x)
                    full += 1
                assert actual == solutions
                sparse += 1
            yes += bool(solutions)
            count += len(solutions)
            mismatches += int(not solutions and all(allowed.values()))
    print('chain inputs 4112, yes, witnesses, incompatible nonempty', yes, count, mismatches)
    print('full threshold sweeps, legal words', sparse, full)
    n = 21
    all_pairs = {(i, j): [(x, y) for x in range(n) for y in range(n) if (x ^ y) % 2 == 0]
                 for i, j in combinations(range(4), 2)}
    g = Chains([n]*4, all_pairs)
    z = (0, 2, 4, 6)
    assert g.decode(g.encode(z)) == z
    print('larger parity graph, positions, tests, max width',
          len(g.guards), len(g.tests), max(len(es) for _, _, es in g.tests))


def check_forests():
    rand = Random(1442)
    trials = removed = failed = 0
    for n in range(2, 11):
        for _ in range(15):
            # Every positive or negative literal can be a dependency.
            guards = [rand.choice([(0, 1), (0, 0)] + [(1 << j, b) for j in range(i+1, n)
                                                       for b in (0, 1)]) for i in range(n)]
            children, order, paths = unary_paths(guards)
            seen = set()
            for size in range(n+1):
                for subset in combinations(order, size):
                    if not all(accepts(guards, [], paths[i]) for i in subset):
                        continue
                    if not all(accepts(guards, [], paths[i] | paths[j]) for i, j in combinations(subset, 2)):
                        failed += 1
                        continue
                    x = word = 0
                    for i in subset:
                        x |= paths[i]
                        word ^= paths[i]
                    for i, j in zip(subset, subset[1:]):
                        word ^= paths[i] & paths[j]
                    assert x == word and accepts(guards, [], x)
                    seen.add(x)
            assert seen == {x for x in range(1 << n) if accepts(guards, [], x)}
            for k in (1, 2):
                terms = [(rand.randrange(1 << n),
                          [e for e in combinations(range(n), 2) if rand.randrange(2)]) for _ in range(k)]
                def value(x):
                    return sum((((x & a).bit_count() + sum((x >> i) & (x >> j) & 1 for i, j in es)) % 2) << t
                               for t, (a, es) in enumerate(terms))
                for x in seen:
                    if value(x)+1 == 1 << k:
                        y, selected = pair_contributions(guards, value, x, k)
                        assert len(selected) <= 2*k
                        trials += 1
                        removed += (y != x)
    print('135 unary forests, negative pairs blocking, certificates, shortened', failed, trials, removed)
    # The leaf allowance is necessary even when every component is a singleton.
    for k in range(1, 6):
        guards = [(0, 1)]*(2*k)
        tests = [(0, 0, [(i, i+1)]) for i in range(0, 2*k, 2)]
        value = lambda x: values(tests, x)
        x = (1 << (2*k))-1
        y, selected = pair_contributions(guards, value, x, k)
        assert x == y and len(selected) == 2*k
        assert not any(value(w)+1 == 1 << k for w in range(x))


if __name__ == '__main__':
    check_chains()
    check_forests()
