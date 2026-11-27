"""Exact pinned exterior contractions and coherent route-reflection controls."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod
from random import Random


@cache
def wedge(a, b):
    if a & b:
        return 0
    parity = 0
    while a:
        low = a & -a
        parity ^= ((low-1) & b).bit_count() & 1
        a ^= low
    return 1-2*parity


def pairmask(vertices):
    ans = 0
    while vertices:
        low = vertices & -vertices
        ans |= 3 << (2*(low.bit_length()-1))
        vertices ^= low
    return ans


def cleaner(table):
    return {k: c for k, c in table.items() if c}


def leaf(e, root, pin, lam):
    a, b = e
    table = Counter()
    if pin != 1:
        table[0, 0] = 1
    if pin != 0:
        for v, s in ((a, 1), (b, -1)):
            for u, t in ((a, 1), (b, -1)):
                if root in (v, u):
                    continue
                x, y = 1 << (2*v), 1 << (2*u+1)
                coeff = s*t*wedge(x, y)
                table[x | y, 0] += coeff
                table[x | y, (1 << a) ^ (1 << b)] += coeff*lam
    return cleaner(table)


class Contraction:
    def __init__(self, edges, root, s, t, lam, order, skew=False):
        self.edges = edges
        self.root = root
        self.required = (1 << s) ^ (1 << t)
        self.lam = lam
        self.vertices = [(1 << a) | (1 << b) for a, b in edges]
        self.children = [None]*len(edges)
        self.ids = [(i,) for i in range(len(edges))]
        self.width = 0
        def build(items):
            if len(items) == 1:
                return items[0]
            i = 1 if skew else len(items)//2
            a, b = build(items[:i]), build(items[i:])
            node = len(self.children)
            self.children.append((a, b))
            self.vertices.append(self.vertices[a] | self.vertices[b])
            self.ids.append(tuple(items))
            return node
        self.top = build(order)
        self.interior = []
        self.boundary = []
        for node in range(len(self.children)):
            outside = 0
            ids = set(self.ids[node])
            for i in range(len(edges)):
                if i not in ids:
                    outside |= self.vertices[i]
            boundary = self.vertices[node] & outside
            self.boundary.append(boundary)
            self.width = max(self.width, boundary.bit_count())
            if self.children[node] is None:
                active = self.vertices[node]
            else:
                a, b = self.children[node]
                active = self.boundary[a] | self.boundary[b]
            self.interior.append(active & ~boundary)
        self.saw_negative = False

    def value(self, pins):
        def solve(node):
            branches = self.children[node]
            if branches is None:
                table = leaf(self.edges[node], self.root, pins.get(node), self.lam)
            else:
                a, b = map(solve, branches)
                table = Counter()
                for (ex, px), coeff in a.items():
                    for (ey, py), other in b.items():
                        sign = wedge(ex, ey)
                        if sign:
                            table[ex | ey, px ^ py] += coeff*other*sign
                table = cleaner(table)
            self.saw_negative |= any(c < 0 for c in table.values())
            forget = self.interior[node]
            ext = pairmask(forget & ~(1 << self.root))
            keep = {(em ^ ext, pm & ~forget): c for (em, pm), c in table.items()
                    if (em & ext) == ext and (pm & forget) == (self.required & forget)}
            return keep
        return solve(self.top).get((0, 0), 0)


def tree_hist(n, edges, s=0, t=1):
    trees = {}
    for chosen in combinations(range(len(edges)), n-1):
        adj = [[] for _ in range(n)]
        for j in chosen:
            a, b = edges[j]
            adj[a].append(b)
            adj[b].append(a)
        ds, queue = {s: 0}, [s]
        while queue:
            v = queue.pop()
            for w in adj[v]:
                if w not in ds:
                    ds[w] = ds[v]+1
                    queue.append(w)
        if len(ds) == n:
            trees[sum(1 << j for j in chosen)] = ds[t]
    return trees


def pinned_corpus():
    graphs = [
        (3, [(0, 1), (0, 1), (1, 2), (2, 0), (2, 2)], 2, 0, 1, F(3, 2)),
        (4, list(combinations(range(4), 2)), 1, 0, 3, 4),
        (6, [(i, j) for i in range(3) for j in range(3, 6)], 4, 0, 1, 3),
    ]
    summary, total_checks = [], 0
    for idx, (n, edges, root, s, t, lam) in enumerate(graphs):
        trees = tree_hist(n, edges, s, t)
        length = len(edges)
        rng = Random(341+idx)
        order = list(range(length))
        rng.shuffle(order)
        dp = Contraction(edges, root, s, t, lam, order)
        other = Contraction(edges, 0, s, t, lam, list(reversed(order)), skew=True)
        z = sum(lam**v for v in trees.values())
        pins = [{}]
        pins += [{i: b} for i, b in product(range(length), range(2))]
        if idx <= 1:
            pins += [{i: b for i, b in enumerate(bits)} for k in range(2, length+1)
                     for bits in product(range(2), repeat=k)]
        else:
            pins += [{j: rng.randrange(2) for j in rng.sample(range(length), rng.randrange(length+1))}
                     for _ in range(40)]
        cache_masses = {}
        for p in pins:
            key = tuple(sorted(p.items()))
            if key in cache_masses:
                continue
            expected = sum(lam**d for T, d in trees.items() if all((T >> i & 1) == b for i, b in key))
            assert dp.value(p) == expected == other.value(p)
            cache_masses[key] = expected
        if idx == 1:
            # The exact sequential amplitudes telescope on all physical K4 trees.
            for T, d in trees.items():
                prefix = ()
                probability = F(1)
                for i in range(length):
                    child = (*prefix, (i, T >> i & 1))
                    probability *= F(cache_masses[child], cache_masses[prefix])
                    prefix = child
                assert probability == F(lam**d, z)
            # Integer coordinates of the prepared coherent reflection on K4.
            amp = [2**d for d in trees.values()]
            ref = [[int(i == j)*z-2*a*b for j, b in enumerate(amp)] for i, a in enumerate(amp)]
            assert all(sum(x*y for x, y in zip(row, amp)) == -z*amp[i] for i, row in enumerate(ref))
            assert all(sum(x*y for x, y in zip(row, col)) == int(i == j)*z*z
                       for i, row in enumerate(ref) for j, col in enumerate(zip(*ref)))
        assert dp.saw_negative and other.saw_negative
        total_checks += len(cache_masses)
        summary.append((len(trees), z, dp.width, other.width))
    return total_checks, summary


def coherent_menu():
    blocks, h = 3, 3
    modes = list(product(range(2), repeat=blocks))
    prior_modes = [(0, 0, 0), (0, 1, 0), (1, 1, 1)]
    perfect = lambda s: sum(b*((1 << h)-1) << (h*j) for j, b in enumerate(s))
    def envelope(s, center):
        return prod(F(144 if a == b else 25, 169) for a, b in zip(s, center))
    # Rational cutoff instead of 2^(-B/2) on this small instance.
    E = {perfect(s) for s in modes if all(envelope(s, c) <= F(1, 3) for c in prior_modes)}
    states = []
    for k, center in enumerate(prior_modes):
        vec = []
        for tree in range(1 << (blocks*h)):
            val = prod(12 if ((tree >> j) & 1) == center[j//h] else 5 for j in range(blocks*h))
            phase = -1 if (tree & (57+16*k)).bit_count() % 2 else 1
            vec.append(F(val*phase, 13**(blocks*h)))
        assert sum(v*v for v in vec) == 1
        for s in modes:
            assert vec[perfect(s)]**2 <= envelope(s, center)**h
        states.append(vec)
    eprob = lambda vec: sum(vec[x]**2 for x in E)
    p = max(map(eprob, states))
    initial = states[0][:]
    seen = [eprob(initial)]
    for k in range(5):
        for tree in range(len(initial)):
            # The physical route has h connectors plus one traversed rung whenever
            # the neighboring local A/B labels agree (A alternates rail by cut).
            d = h*blocks+sum(((tree >> j) ^ (tree >> (j+1))) & 1 == 0
                             for j in range(h*blocks-1) if j % h < h-1)
            if d % (k+2) == 1:
                initial[tree] *= -1
        prior = states[(k+1) % len(states)]
        overlap = sum(a*b for a, b in zip(initial, prior))
        initial = [a-2*overlap*b for a, b in zip(initial, prior)]
        mass = eprob(initial)
        assert mass <= (2*(k+1)+1)**2*p
        assert sum(a*a for a in initial) == 1
        seen.append(mass)
    assert E and p > 0 and (2*5+1)**2*p < F(1, 2)
    return len(E), float(p), [float(x) for x in seen]


def annealing_control():
    # The Hamilton paths of the r=2 ladder have total uniform probability 2/30.
    edges = [(1, 2), (3, 4), (0, 1), (0, 2), (1, 3), (2, 4), (3, 5), (4, 5)]
    hist = Counter(tree_hist(6, edges, 0, 5).values())
    assert hist[max(hist)] == 2 and sum(hist.values()) == 30
    # Amplifying all six Hamiltonian marker blocks directly from the ordinary tree state.
    p = F(1, 15**6)
    a = b = F(1)
    for q in range(33):
        assert p*a*a + (1-p)*b*b == 1 and p*a*a <= (2*q+1)**2*p
        a, b = (1-2*p)*a+2*(1-p)*b, -2*p*a+(1-2*p)*b
    # Exact two-step overlaps for 16 intermediate amplitudes; each original edge is doubled.
    def z(lam):
        return sum(n*lam**(2*d) for d, n in hist.items())
    fidelities = []
    for k in range(16):
        u, v = F(16+k, 16), F(17+k, 16)
        squared = z(u*v)**2/(z(u*u)*z(v*v))
        fidelities.append(squared**6)
    assert min(fidelities) > F(9, 10) and prod(fidelities) > F(1, 2)
    return dict(sorted(hist.items())), p, float(min(fidelities)), float(prod(fidelities))


if __name__ == "__main__":
    print("pinned contractions, and (tree count, partition, two widths)", pinned_corpus())
    print("retained sectors, maximum prior mass, coherent trajectory masses", coherent_menu())
    print("ladder distance histogram, ordinary marker mass, minimum and product fidelity",
          annealing_control())
