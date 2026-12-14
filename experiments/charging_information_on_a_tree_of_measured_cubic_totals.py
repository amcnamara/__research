"""Test a sum of actual classical information costs on subcubic trees.

Represent shores by masks of the original flags, including redundant ones.
Everything except displayed entropy sums uses integer counts and thresholds.
"""
from collections import Counter, defaultdict
from itertools import product
from math import fsum, log2

from fair_selector_mass_on_the_cubic_graph import cubic, linear
from measuring_information_between_cubic_partial_totals_before_selection import (
    moment, record_price, shared,
)


def tree(leaves, balanced=True):
    if len(leaves) == 1:
        return leaves[0]
    at = len(leaves)//2 if balanced else 1
    return tree(leaves[:at], balanced), tree(leaves[at:], balanced)


def ordered(xs):
    if len(xs) == 1:
        yield xs[0]
    for k in range(1, len(xs)):
        yield from product(ordered(xs[:k]), ordered(xs[k:]))


class Layout:
    def __init__(self, m, branches):
        self.m = m
        self.adj = [[] for _ in range(m)]
        self.leaf_mask = {}
        full = (1 << m)-1

        def join(a, b, mask):
            self.adj[a].append(b)
            self.adj[b].append(a)
            self.leaf_mask[a, b] = mask
            self.leaf_mask[b, a] = full ^ mask

        def enter(t):
            if isinstance(t, int):
                return t, 1 << t
            (x, a), (y, b) = map(enter, t)
            root = len(self.adj)
            self.adj.append([])
            assert not a & b
            join(x, root, a)
            join(y, root, b)
            return root, a | b

        if len(branches) == 2:  # suppress the degree-two root
            (x, a), (y, b) = map(enter, branches)
            assert a ^ b == full
            join(x, y, a)
        else:
            root = len(self.adj)
            self.adj.append([])
            for part in branches:
                x, a = enter(part)
                join(x, root, a)
        assert all(len(neighbors) == (1 if x < m else 3)
                   for x, neighbors in enumerate(self.adj))
        self.edges = sorted((a, b) for a, b in self.leaf_mask if a < b)
        assert len(self.edges) == 2*m-3


def edge(a, b):
    return (a, b) if a < b else (b, a)


def balls(layout, w, surprise, threshold, loss, steps, reverse=False):
    """Pick a minimal head side and exhibit all radii from its boundary."""
    light = {e for e, value in w.items() if value < threshold}
    heavy = len(w)-len(light)
    heads = {}
    for a, b in light:
        ua, ub = surprise[a, b], surprise[b, a]
        if min(ua, ub) > w[a, b] + loss:
            assert max(ua, ub) < 2*(threshold+loss)
            return None  # encode the two small sides of this edge
        x, y = (a, b) if (ua < ub or (ua == ub and not reverse)) else (b, a)
        heads[y, x] = layout.leaf_mask[y, x].bit_count()
    start = min(heads, key=lambda e: (heads[e], e), default=(0, None))
    root, blocked = start
    region = {root: 0}
    stack = [(root, blocked)]
    while stack:
        x, parent = stack.pop()
        for y in layout.adj[x]:
            if y == parent:
                continue
            e = edge(x, y)
            if e in light:
                assert (x, y) in heads
            region[y] = region[x] + (e in light)
            stack.append((y, x))
    charged = set()
    previous = None
    candidates = []
    for radius in range(steps):
        inner = {x for x, cost in region.items() if cost <= radius}
        cut = {(y, x) for x in inner for y in layout.adj[x] if y not in inner}
        assert len(inner) <= (heavy+1 if not radius else 2*previous + heavy+2)
        previous = len(inner)
        assert len(cut) <= len(inner)+2 <= (heavy+2) << steps
        assert all((x, y) in heads for y, x in cut)
        paid = {edge(x, y) for y, x in cut if (x, y) != start}
        assert not paid & charged
        charged.update(paid)
        charge = sum(w[e] for e in paid)
        leaves = sum(1 << x for x in inner if x < layout.m)
        assert leaves + sum(layout.leaf_mask[d] for d in cut) == (1 << layout.m)-1
        assert leaves.bit_count()+sum(layout.leaf_mask[d].bit_count() for d in cut) == layout.m
        candidates.append((charge, radius, cut, leaves))
    charge, radius, cut, leaves = min(candidates)
    assert steps*charge <= sum(w.values())
    return charge, radius, cut, leaves, heavy, heads


def scores(layout, h, outcomes):
    rows = {}
    for e in layout.edges:
        side = layout.leaf_mask[e]
        counts = Counter()
        for z, p, _ in outcomes:
            counts[linear(h, z & side), linear(h, z & ~side)] += p
        rows[e] = record_price(counts)
    return rows


def decode(layout, h, graph, rows, w, loss, threshold, z, ans):
    """Reconstruct a list of candidate labels from the boundary header.

    Give the receiver the marginal tables, oriented edges and their
    integer prices, plus only the actual bits of the interior leaves.
    """
    if ans is None:
        return
    charge, _, cut, leaves, _, _ = ans
    atoms = []
    for a, b in sorted(cut):
        table = rows[edge(a, b)]
        prior = table[3 if a < b else 4]
        bits = w[edge(a, b)]+loss+1
        values = {u for u, cost in prior.items() if cost < bits}
        assert 0 < len(values) <= 1 << bits
        atoms.append((bits, values))
    total = sum(width for width, _ in atoms)
    assert total <= charge+threshold+len(cut)*(loss+1)
    small = used = 0
    possible = {linear(h, z & leaves)}
    for width, values in atoms:
        if 3*small < total:
            small += width
        possible = {u ^ v for u in possible for v in values}
        used += width
    assert used == total and total <= 3*small <= total + 3*(threshold+loss)
    valid = sorted(possible & graph)
    n = len(valid)
    assert n*n <= (n + (2 << (2*small))) << (total-small)
    assert n**3 <= 1 << (2*total + 3*(threshold+loss+2))
    y = linear(h, z)
    assert valid[valid.index(y)] == y


def controls():
    for b in (4, 8):
        q = 1 << b
        graph = cubic(b)
        h = [1 << x for x in range(2*b)]
        for balanced in (False, True):
            t = Layout(2*b, tree(list(range(2*b)), balanced))
            for den in (b, q):
                source = shared(b, den)
                info = fsum(a[6] for a in scores(t, h, source).values())/(den*q)
                print("field", b, "balanced", balanced, "1/p", den,
                      "edges", len(t.edges), "preselection", round(info, 9))
            # Uniform product on the same coordinates, retention 1/q.
            full = (1 << (2*b))-1
            for e in t.edges:
                side = t.leaf_mask[e].bit_count()
                assert (1 << side)*(1 << (full.bit_count()-side)) == q*q
            if b == 4:
                product_rows = [(z, 1, z in graph) for z in range(q*q)]
                assert all(a[6] == 0 for a in scores(t, h, product_rows).values())
            # A uniform-product mixture at exact graph membership 1/b.
            mixture = [(z, q-1 if z in graph else b-1, z in graph) for z in range(q*q)]
            denom = b*q*(q-1)
            assert sum(f for _, f, _ in mixture) == denom
            assert sum(f for _, f, ok in mixture if ok)*b == denom
            mixed = scores(t, h, mixture)
            for e, row in mixed.items():
                side = t.leaf_mask[e].bit_count()
                assert row[6] <= q*(q-b)*min(side, 2*b-side)+1e-8
            print("mixture", b, balanced, fsum(row[6] for row in mixed.values())/denom)


def inspect(layout, h, graph, outcomes, stats):
    rows = scores(layout, h, outcomes)
    for z, _, ok in outcomes:
        if not ok:
            continue
        w, surprise = {}, {}
        loss = 0
        for (a, b), row in rows.items():
            mask = layout.leaf_mask[a, b]
            l, r = linear(h, z & mask), linear(h, z & ~mask)
            s = surprise[a, b] = row[3][l]
            t = surprise[b, a] = row[4][r]
            w[a, b] = row[5][l, r]
            loss = max(loss, moment(s, t, layout.m)-w[a, b])
        for threshold, loss in product((1, 2, 3), (loss, loss+1)):
            if threshold+loss > layout.m:
                continue
            for reverse in (False, True):
                ans = balls(layout, w, surprise, threshold, loss, 3, reverse)
                decode(layout, h, graph, rows, w, loss, threshold, z, ans)
                stats["trials"] += 1
                if ans is None:
                    stats["both"] += 1
                else:
                    stats["headers"] += 1
                    stats["heavy"] += int(ans[4] > 0)


def small_shapes():
    stats = Counter()
    for b in (2, 3, 4):
        graph = cubic(b)
        h = [1 << x for x in range(2*b)]
        for shape in ordered(tuple(range(2*b))):
            layout = Layout(len(h), shape)
            stats["trees"] += 1
            for den in (1, b):
                inspect(layout, h, graph, shared(b, den), stats)
        tripled = tuple(tree(list(range(i*2*b, (i+1)*2*b))) for i in range(3))
        repeated = [(z | z << (2*b) | z << (4*b), f, ok) for z, f, ok in shared(b, b)]
        inspect(Layout(6*b, tripled), h*3, graph, repeated, stats)
    assert stats["both"] and stats["heavy"] and stats["headers"]
    print("all ordered binary shapes at 4,6,8 leaves and triple trees", dict(stats))


def repeated_arms(b):
    """Odd b. Three copies of every bit. On each arm a rooted balanced
    split of x from x^3. The stars meet at a common central vertex.
    Every cut inside one arm ignores the other two, by cancellation.
    """
    assert b % 2
    layout = Layout(6*b, tuple(tree(list(range(i*2*b, (i+1)*2*b))) for i in range(3)))
    surprise, w = {}, {}
    loss = info = 0
    for e in layout.edges:
        a, d = e
        m = layout.leaf_mask[e]
        parity = (m ^ (m >> (2*b)) ^ (m >> (4*b))) & ((1 << (2*b))-1)
        size = parity.bit_count()
        # One side is empty, a subset of x, or a subset of x^3.
        assert min(size, 2*b-size) == 0 or any(
            not (s & ((1 << b)-1) and s >> b)
            for s in (parity, parity ^ ((1 << (2*b))-1)))
        left = surprise[a, d] = min(b, size)
        right = surprise[d, a] = min(b, 2*b-size)
        cost = left+right-b
        info += cost
        w[e] = max(0, cost-2)
        loss = max(loss, moment(left, right, 6*b)-w[e])
    charge, radius, _, _, heavy, heads = balls(layout, w, surprise, 32, loss, 4)
    # Each arm boundary points away from the center. No global root
    # could attract every light edge at once.
    center = 6*b
    assert len(layout.adj[center]) == 3
    assert all((child, center) in heads for child in layout.adj[center])
    assert loss == 2 and charge > 0
    # Two more radii reach tiny, zero-price leaves of the contracted tree.
    # This does not give a zero-bit description of their boundary values.
    later = balls(layout, w, surprise, 32, loss, 6)
    assert later[0] == 0 and later[1] == 4 and len(later[2]) > 1000
    print("repeated arms", b, "leaves", layout.m, "I", info, "heavy", heavy,
          "light budget", charge, "radius", radius, "later boundary", len(later[2]))


def growing():
    for b in (64, 256, 1024):
        p = 1/b
        hp = -p*log2(p)-(1-p)*log2(1-p)
        upper = p*2*b*log2(2*b)+(4*b-3)*hp
        lower = p*b*b-(2*b-1)*(p*log2(3)+hp)
        assert lower > upper
        print(b, "rare caterpillar ≥", lower, "balanced ≤", upper)
    # Independent marginals plus a graph branch, not a giant tree build.
    # Use a conservative integer upper bound for the exceptional cutoff.
    for bits in (64, 128, 256, 1024):
        b, m = 1 << bits, 2 << bits
        a = (4*m-1).bit_length()
        t = (6*(2*m-3)*(1+2*m)*m*b-1).bit_length()
        threshold = b//bits
        levels = bits-5*bits.bit_length()
        D = 10*(a+t+2) << levels
        left = b-8-a-4*(threshold+t)-2*D
        numerator = left * 3*levels*threshold
        denominator = 2*threshold+3*levels*D
        assert numerator > 0 and numerator <= 2*bits*b*denominator
        print("H=2^", bits, "certified ratio to p H log₂ H",
              round(numerator/(denominator*b*bits), 7))


if __name__ == "__main__":
    controls()
    small_shapes()
    repeated_arms(1023)
    growing()
