"""Charge successful tapes individually before conditioning on the cubic graph."""

from collections import Counter, defaultdict
from itertools import product
from math import log2, prod
from random import Random

from fair_selector_mass_on_the_cubic_graph import cubic, linear, run
from one_guard_readouts_by_binary_group_products import bits
from sidon_interfaces import rank


def entropy(c):
    n = sum(c.values())
    return sum(w / n * log2(n/w) for w in c.values())


def powers(c, n, e):
    return sum((w / n)**e for w in c.values())


def inspect(g, h, panels, b, shift, keep):
    s = cubic(b)
    m, d = len(g), len(panels)
    assert len(h) == m and sum(panels) == (1 << m)-1
    known = 0
    for layer in panels:
        assert not layer & known and layer
        for j in bits(layer):
            assert not g[j][0] & ~known
        known |= layer
    outputs, accepted = [], {}
    for z in range(1 << m):
        x, _ = run(g, z)
        y = shift ^ linear(h, x)
        outputs.append(y)
        if y in s and keep(z, x):
            accepted[z] = y
    law = Counter(accepted.values())
    exponents = [(0.5, 1.5), (log2(4/3), 4/3)]
    averages = {a: [] for a, _ in exponents}
    ranks = []
    for panel in panels:
        totals, hits = defaultdict(Counter), defaultdict(Counter)
        w = 1 << panel.bit_count()
        # Evaluate at every tape, including those removed by the final test.
        for z, y in enumerate(outputs):
            base = z & ~panel
            columns = [outputs[base] ^ outputs[base | 1 << j] for j in bits(panel)]
            assert outputs[base] ^ linear(columns,
                sum(((z >> j) & 1) << k for k, j in enumerate(bits(panel)))) == y
            totals[base][y] += 1
            if z in accepted:
                hits[base][y] += 1
        hist = Counter()
        for base, c in totals.items():
            r = rank([y ^ outputs[base] for y in c])
            hist[r] += 1
            assert len(c) == 1 << r and set(c.values()) == {w >> r}
            size = len(s & c.keys())
            assert size * (size-1) <= 2*((1 << r)-1)
            assert 4*size*size <= 9*(1 << r)
            assert size < 3 or 4*size <= 3*(1 << r)
        ranks.append(hist)
        for a, budget in exponents:
            u = Counter()
            for c in hits.values():
                assert powers(c, w, 1-a) <= budget + 1e-12
                for y, value in c.items():
                    u[y] += (value/w)**(1-a) / len(totals)
            averages[a].append(u)
    if law:
        cost = m - log2(len(accepted))
        for a, budget in exponents:
            for y, val in law.items():
                assert (val/(1 << m))**(d-a) <= prod(t[y] for t in averages[a])*(1+1e-10)
            assert powers(law, 1 << m, 1-a/d) <= budget + 1e-11
            assert a * entropy(law) <= (d-a)*cost+d*log2(budget)+1e-11
    return law, ranks


def dependent():
    g = [(k << 5,c) for k,c in [(1,0),(2,1),(3,1),(3,0),(2,1)]]+[(0,1)]*9
    h = [1,4,1,0,6]+[0,5,1,0,5,1,5,0,1]
    for keep, want in [(lambda z,x: True, [3072,3072,1024,1024]),
                       (lambda z,x: (z%11+x%5)%7 < 4, [1720,1749,576,581])]:
        law, ranks = inspect(g, h, [(1 << 14)-32,31], 2, 0, keep)
        assert [law[i] for i in [0,5,6,7]] == want
        print("14 controls, hits, conditional H, ranks", sorted(law.items()), entropy(law), ranks)
    # Give three of the four points of an affine plane unit label multiplicity.
    law, ranks = inspect([(0,1)]*2, [5,6], [3], 2, 0, lambda z,x: True)
    assert law == {0:1,5:1,6:1} and powers(law,4,0.5) == 1.5


def tree(b):
    """In heap order, reverse the flag indices to respect descending evaluation."""
    m = (1 << b)-1
    gate = [None] * m
    live = [(0,1)]
    panels = []
    for _ in range(b):
        children, mask = [], 0
        for row, c in live:
            m -= 1
            gate[m] = row, c
            bit = 1 << m
            mask |= bit
            children.extend([(row ^ bit,c), (bit,0)])
        panels.append(mask)
        live = children
    assert m == 0
    labels = sorted(cubic(b))
    columns = [0]*len(gate)
    shift = 0
    for y, (row, c) in zip(labels, live, strict=True):
        shift ^= y*c
        for j in bits(row):
            columns[j] ^= y
    if b <= 4:
        law, _ = inspect(gate, columns, panels, b, shift, lambda z,x: True)
        assert law == {y:1 << (len(gate)-b) for y in labels}
    # Check every root-to-leaf pattern against arbitrary dead-control values.
    for pattern in range(1 << b):
        for fill in [0, (1 << len(gate))-1]:
            z = fill
            prefix = 0
            for j in range(b):
                flag = len(gate)-(1 << j)-prefix
                q = pattern >> (b-1-j) & 1
                z = (z & ~(1 << flag)) | q << flag
                prefix = 2*prefix+q
            x, active = run(gate,z)
            assert active.bit_count() == b
            assert shift ^ linear(columns,x) == labels[pattern]
    print("tree depth, controls, active paths", b, len(gate), len(labels))


def varied():
    rng = Random(42167)
    totals = Counter()
    for d, case in product(range(1,6), range(28)):
        sizes = [1]*d
        for _ in range(10-d):
            sizes[rng.randrange(d)] += 1
        g, panels = [], []
        before, pos = 0, 10
        for size in sizes:
            pos -= size
            block = ((1 << size)-1) << pos
            panels.append(block)
            g = [(rng.getrandbits(10) & before, rng.getrandbits(1)) for _ in range(size)] + g
            before |= block
        h = [rng.randrange(16) for _ in g]
        law, _ = inspect(g,h,panels,2,rng.randrange(16),
                          lambda z,x: (z+x*case) % 5 <= case % 5)
        totals[(d, bool(law))] += 1
    print("140 direct trials, nonempty by depth", sorted(totals.items()))


if __name__ == "__main__":
    dependent()
    varied()
    for width in range(2,9):
        tree(width)
