"""Exhaust all legal site readings and all actual individual labels.

Each site test fixes all three incident colors, even if a literal
single-record test sees only part of them. The switching clause at a
shared site uses the same Boolean bit on the two graphs.
"""
from collections import Counter, defaultdict
from itertools import product

from shared_demand_sites_in_two_cubic_charge_graphs import Demands, FrozenForest
from normalized_cubic_slices_on_a_signed_three_sat_input import direction, holds


def completions(p):
    by_prime = {}
    for b in (0, 1):
        mult = Counter()
        checks = Counter()
        for extra in product(range(2), repeat=13):
            control = p.control(b, extra)
            total = sum(control[i] for i in p.source)
            for q in (3, 5, 15):
                if total % q == 0:
                    mult[q] += 1
                    if b != p.k:
                        for j in p.source:
                            sig = j, control[j], q
                            checks[sig] += 1
                            by_prime[sig] = control
                        by_prime[None, 0, q] = control
        print("fixed, marker, counts mod 3/5/15", p.k, b,
              [mult[q] for q in (3, 5, 15)])
        assert mult[15] == int(b == p.k)
        if b != p.k:
            for j in range(6, 19):
                for val in (0, 1):
                    assert [checks[j, val, q] for q in (3, 5)] == [1365, 715]
    return by_prime


def global_controls(p):
    words = []
    for b in (0, 1):
        ctrl = p.control(b, [b]*13)
        ctrl[19] = b
        forest = FrozenForest(p)
        flows = {}
        for q in (3, 5):
            flows[q], delta = forest.complete(p, q, ctrl)
            assert delta == 0
        z = p.full(ctrl, flows)
        failed = [j for j, row in enumerate(p.rows) if not holds(row, z)]
        assert failed == ([] if b == p.k else [9])
        assert z[2] == b
        words.append(z)
    return words[p.k]


def check(k):
    p = Demands(k)
    true = global_controls(p)
    fillings = completions(p)
    names = p.labels()
    assert sum(w.items() <= true.items() for w in names) == p.n+len(p.rows)
    group = defaultdict(list)
    for i in range(1, p.n+1):
        group[p.owner[i]].append((i, range(2*i-2, 2*i)))
    for i, owner in enumerate(p.where):
        a = 2*p.n+7*i
        group[owner].append((-1-i, range(a, a+7)))
    C, zero = set(), set()

    def mark(owner, sample):
        # Map the local assignment to physical variable and clause labels.
        for j, block in group[owner]:
            if j < 0:
                assert holds(p.rows[-1-j], sample)
            live, = [t for t in block if names[t].items() <= sample.items()]
            C.add(live)
            zero.update(t for t in block if t != live)

    for bit in (0, 1):
        ctrl = p.control(1-k, [bit]*13)
        ctrl.update({d: bit for seg in p.frees for d, _ in seg})
        mark(0, ctrl)
    joints = states = lifts = 0
    for v, es in p.inc.items():
        forest = FrozenForest(p, v)
        j = p.pin.get(v)
        signs = [0] if j is None else [1-k] if j == 1 else [k] if j == 19 else [0, 1]
        for b in signs:
            local = {}
            for q in (3, 5):
                local[q] = []
                bad = 0
                for colors in product(range(q), repeat=3):
                    if (sum(direction(v, e)*x for e, x in zip(es, colors))-b) % q:
                        continue
                    a = p.view(q, v, b, colors)
                    mark((q, v), a)
                    local[q].append(a)
                    states += 1
                    for first in (3, 5):
                        ctrl = fillings[j, b, first]
                        flow, delta = forest.complete(p, q, ctrl, colors)
                        assert bool(delta) == (first != q)
                        assert tuple(flow[e] for e in es) == colors
                        # Check every divergence in the extended graph.
                        value = dict.fromkeys(p.adj, 0)
                        for (u, w), z in flow.items():
                            value[u] += z
                            value[w] -= z
                        value[forest.root] += delta
                        for site, e in p.source.items():
                            value[e[0]] -= ctrl[site]
                        assert all(x % q == 0 for x in value.values())
                        bad += bool(delta)
                        lifts += 1
                assert len(local[q]) == bad == q*q
            if j is not None:
                for w, z in product(local[3], local[5]):
                    assert set(w.keys() & z.keys()) == {3, j} and w[j] == z[j] == b
                    joints += 1
    assert states == (200+13)*(9+25) and joints == (15+13)*9*25
    assert len(C | zero) == p.L
    assert (3 in C) == (k == 0)
    assert (3 in zero) == (k == 1)
    sizes = Counter(sum(i in C for i in scope) for groups in group.values()
                    for _, scope in groups)
    assert 0 not in sizes
    print("Nvars, Nclauses, L, m, honest blocks", p.n, len(p.rows), p.L, p.m,
          p.n+len(p.rows))
    print("positive, negative, both, support histogram", len(C), len(zero),
          len(C & zero), dict(sorted(sizes.items())))
    print("readings, completed lifts, joint views", states, lifts, joints)
    return p, C


if __name__ == '__main__':
    for k in (0, 1):
        check(k)
