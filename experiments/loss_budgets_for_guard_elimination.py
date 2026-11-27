"""Exact controls for native minimax loss with fixed parity or site interfaces."""

from collections import defaultdict
from itertools import combinations, permutations, product
from math import log, sqrt
from random import Random


# A block lists right endpoints u,v, the pole activating it, and right negations.
def values(row, y):
    u, v, _, f, g = row
    return ((y >> u) & 1) ^ f, ((y >> v) & 1) ^ g


def guard_loss(guard, bit, y, raw):
    out = 0
    for row in guard:
        x, z = values(row, y)
        active = bit == row[2]
        out += (active + x + z == 2) if raw else (active and x != z)
    return out


def signature(y, future, raw):
    if raw:
        sites = {j for guard in future for row in guard for j in row[:2]}
        return y & sum(1 << j for j in sites)
    return tuple(((y >> u) ^ (y >> v)) & 1
                 for guard in future for u, v, *_ in guard)


def interface_fibers(future, n, raw):
    fibers = defaultdict(list)
    for y in range(1 << n):
        fibers[signature(y, future, raw)].append(y)
    return fibers


def brute_price(batch, future, n, raw):
    loss = [sum(min(guard_loss(guard, 0, y, raw), guard_loss(guard, 1, y, raw))
                for guard in batch) for y in range(1 << n)]
    return max(min(loss[y] for y in ys)
               for ys in interface_fibers(future, n, raw).values())


def component_labels(future, n):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for guard in future:
        for u, v, *_ in guard:
            parent[find(u)] = find(v)
    return [find(i) for i in range(n)]


def code_radius(guard, bit, labels):
    pole = [(u, v) for u, v, active, *_ in guard if active == bit]
    generators = [sum(((labels[u] == c) ^ (labels[v] == c)) << i
                      for i, (u, v) in enumerate(pole)) for c in set(labels)]
    code = {0}
    for gen in generators:
        code |= {t ^ gen for t in code}
    return max(min((t^w).bit_count() for w in code) for t in range(1 << len(pole)))


def formula_prices(guard, future, n):
    labels = component_labels(future, n)
    gate = min(code_radius(guard, b, labels) for b in (0, 1))
    sites = {j for g in future for row in g for j in row[:2]}
    fully_shared = sum(u in sites and v in sites for u, v, *_ in guard)
    return gate, fully_shared//2


def sample_formula(rng, n, count):
    used = set()
    guards = []
    edges = list(combinations(range(n), 2))
    for _ in range(count):
        rng.shuffle(edges)
        chosen = []
        remaining = set(range(n))
        for u, v in edges:
            if (u, v) not in used and u in remaining and v in remaining:
                used.add((u, v))
                remaining.difference_update((u, v))
                chosen.append((u, v, rng.randrange(2), rng.randrange(2), rng.randrange(2)))
                if len(chosen) == 3:
                    break
        guards.append(chosen)
    return guards


def order_and_minimax_checks():
    rng = Random(82347)
    comparisons = extensions = orders = 0
    positive_prices = [0, 0]
    for _ in range(24):
        n = 6
        guards = sample_formula(rng, n, 4)
        m = sum(map(len, guards))
        imbalances = [abs(len(g)-2*sum(row[2] for row in g)) for g in guards]
        prices = {}
        for i, guard in enumerate(guards):
            others = [j for j in range(len(guards)) if j != i]
            for size in range(len(others)+1):
                for kept in combinations(others, size):
                    future = [guards[j] for j in kept]
                    estimates = formula_prices(guard, future, n)
                    prices[i, frozenset(kept)] = estimates
                    for raw in (False, True):
                        assert brute_price([guard], future, n, raw) == estimates[raw]
                        positive_prices[raw] += estimates[raw] > 0
                        comparisons += 1
        for order in permutations(range(len(guards))):
            bounds = [0, 0]
            for t, i in enumerate(order):
                b = prices[i, frozenset(order[t+1:])]
                for raw in (False, True):
                    bounds[raw] += b[raw]
            assert 3*m/8 - bounds[1] <= (n+len(guards))/2-m/8
            assert m/4 - bounds[0] <= sum(imbalances)/4+sqrt(m*n*log(2)/2)
            # Start from an empty future with randomly chosen right labels and
            # record the extension. Earlier costs must survive every later step.
            for raw in (False, True):
                bits, y = {}, rng.randrange(1 << n)
                for t in range(len(order)-1, -1, -1):
                    i = order[t]
                    kept = order[t+1:]
                    future = [guards[j] for j in kept]
                    prior = [guard_loss(guards[j], bits[j], y, raw) for j in kept]
                    target = signature(y, future, raw)
                    candidates = [(guard_loss(guards[i], bit, z, raw), bit, z)
                                  for z in range(1 << n) if signature(z, future, raw) == target
                                  for bit in (0, 1)]
                    cost, bits[i], y = min(candidates)
                    assert cost <= prices[i, frozenset(kept)][raw]
                    assert prior == [guard_loss(guards[j], bits[j], y, raw) for j in kept]
                    extensions += 1
                assert sum(guard_loss(g, bits[j], y, raw)
                           for j, g in enumerate(guards)) <= bounds[raw]
            orders += 1
    assert min(positive_prices) > 0
    return comparisons, extensions, orders, positive_prices


def forest_and_cycle_checks():
    # The batch right graph is the path 0-1-2-3-4. Within each guard its two
    # poles are disjoint. Future interfaces may constrain any two path parities.
    layout = [(0, 1, 0), (2, 3, 1), (1, 2, 1), (3, 4, 0)]
    future_rows = [(0, 2), (1, 3), (0, 3), (1, 4), (0, 4)]
    invariance = 0
    for kept in list(combinations(future_rows, 2)) + [tuple(future_rows)]:
        future = [[(u,v,0,0,0)] for u,v in kept]
        observed = set()
        for signs in product(range(2), repeat=len(layout)):
            rows = [(u,v,p,0,s) for (u,v,p), s in zip(layout, signs)]
            observed.add(brute_price([rows[:2], rows[2:]], future, 5, False))
            invariance += 1
        assert len(observed) == 1
    # All eight forbidden ternary words, one private triangle per word. Failed
    # triples cost one active edge on a negative cycle, zero on a positive one.
    for negative in (0, 1):
        optimum = 8
        for bits in product(range(2), repeat=3):
            loss = 0
            for pattern in product(range(2), repeat=3):
                loss += min(sum(bits[j] == pattern[j] and
                                (right[j] ^ right[(j+1) % 3]) != (negative and j == 2)
                                for j in range(3))
                            for right in product(range(2), repeat=3))
            optimum = min(optimum, loss)
        assert optimum == negative
    return invariance


def calibration():
    # Each pole contributes one cycle edge and two private edges per guard.
    guards = []
    n = 8
    for i in range(4):
        guard = []
        for pole in (0,1):
            guard.append((4*pole+i, 4*pole+(i+1) % 4, pole, 0, 0))
            for _ in range(2):
                guard.append((n,n+1,pole,0,0))
                n += 2
        guards.append(guard)
    first = [formula_prices(guard, [g for j,g in enumerate(guards) if j != i], n)[0]
             for i,guard in enumerate(guards)]
    assert first == [1]*4


if __name__ == '__main__':
    comparisons, extensions, orders, positive = order_and_minimax_checks()
    signings = forest_and_cycle_checks()
    calibration()
    print(f'{comparisons} exact interface prices, including nonzero counts {positive}')
    print(f'{extensions} reverse extensions over {orders} orders; both site budgets passed')
    print(f'{signings} forest signing/interface tests, cyclic foil has minima 0 and 1')
    print('Four six-block guards each have initial gated price 1')
