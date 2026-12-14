"""Cut pruning and exact small conditional Fourier paths. Bits set encode minus signs."""

from fractions import Fraction as Q
from itertools import combinations


def subsets(mask):
    start = mask
    while True:
        yield mask
        if not mask:
            return
        mask = (mask - 1) & start


def bits(mask):
    return [i for i in range(mask.bit_length()) if (mask >> i) & 1]


def chi(t, x):
    return 1 - 2 * ((t & x).bit_count() & 1)


class Cubic:
    def __init__(self, v, edges, defect=0):
        self.v, self.m = v, len(edges)
        self.vertices, self.edges = (1 << v) - 1, (1 << len(edges)) - 1
        self.stars = tuple(sum(1 << k for k, e in enumerate(edges) if i in e) for i in range(v))
        self.defect = defect
        self.cut, self.touch, self.volume = [0], [0], [0]
        for u in range(1, self.vertices + 1):
            s = self.stars[(u & -u).bit_length() - 1]
            p = u & (u - 1)
            self.cut.append(self.cut[p] ^ s)
            self.touch.append(self.touch[p] | s)
            self.volume.append(self.volume[p] + s.bit_count())
        self.small = [u for u in range(1, self.vertices + 1) if 2 * u.bit_count() <= v]
        assert all(self.cut[u].bit_count() >= max(2, Q(u.bit_count(), 32)) for u in self.small)
        self.peel = {0: (0, 0)}
        self.bonds = {}

    def close(self, j):
        """Exposure closure depends only on the role graph and charged set j."""
        if j in self.peel:
            return self.peel[j]
        r = 0
        live = j
        while True:
            for u in self.small:
                if u & r:
                    continue
                boundary = (self.cut[u] & ~live).bit_count()
                if boundary <= 1 or 128 * boundary < u.bit_count():
                    new = self.touch[u] & ~live
                    assert 128 * new.bit_count() <= 64 * self.volume[u] + u.bit_count()
                    live |= new
                    r |= u
                    assert (
                        128 * live.bit_count()
                        <= 128 * j.bit_count() + 64 * self.volume[r] + r.bit_count()
                    )
                    assert 2 * live.bit_count() >= self.volume[r] + self.cut[r].bit_count()
                    if 2 * r.bit_count() <= self.v:
                        assert r.bit_count() <= 128 * j.bit_count()
                    break
            else:
                self.peel[j] = (live, r)
                return live, r

    def cuts(self, j):
        if j not in self.bonds:
            self.bonds[j] = sorted({c & ~j for c in self.cut} - {0})
        return self.bonds[j]

    def moments(self, d):
        """Move the charge to the unique component containing over half the vertices."""
        for j in range(self.edges + 1):
            if j.bit_count() > d:
                continue
            sizes = []
            unseen = self.vertices
            while unseen:
                c = unseen & -unseen
                while self.cut[c] & ~j:
                    e = (self.cut[c] & ~j) & -(self.cut[c] & ~j)
                    c |= sum(1 << i for i, s in enumerate(self.stars) if s & e)
                unseen ^= c
                sizes.append(c.bit_count())
            assert 2 * max(sizes) > self.v
        return {
            self.cut[u]: chi(u, 1 << self.defect)
            for u in [0] + self.small
            if self.cut[u].bit_count() <= d
        }


def graph(cube=False, split=False):
    v = 8 if cube else 4
    edges = [(a, b) for a, b in combinations(range(v), 2) if not cube or (a ^ b).bit_count() == 1]
    if split:
        a, b = edges.pop(0)
        edges.extend(((a, v), (b, v)))
    return Cubic(v + int(split), edges, v if split else 0)


def leaf_moment(law, j, a, t):
    """Normalized cylinder on j, multiplied by parity t."""
    return sum(chi(u, a) * law.get(u ^ t, 0) for u in subsets(j))


def probe_density(mask):
    """A first cut chooses which second cut is biased. Coordinates above five are inert."""
    return (3 + chi(7, mask)) * (1 + chi(24 if chi(7, mask) == 1 else 40, mask))


def path_costs(ambient):
    """Aggregate charged paths for all injections, summing over both sign branches."""
    from functools import cache
    from itertools import permutations

    g = graph()
    mass = [probe_density(mask) for mask in range(64)]

    @cache
    def spectrum(live, answer):
        vals = [x for x in range(64) if x & live == answer]
        base = sum(mass[x] for x in vals)
        if base == 0:
            return {}
        return {
            t: abs(Q(sum(mass[x] * chi(t, x) for x in vals), base)) * 2 ** t.bit_count()
            for t in subsets(63 ^ live)
            if t
        }

    totals = []
    reached = set()
    for order in permutations(range(ambient), 6):
        image = [0]
        for i in order:
            image.extend([t | (1 << i) for t in image])

        def walk(j, a, image=image, order=order):
            live, _ = g.close(j)
            values = spectrum(image[live] & 63, image[a] & 63)
            total, avoidable, weight = 0, False, 0
            for t in g.cuts(live):
                w = values.get(image[t], 0)
                if not w:
                    continue
                weight += w
                if order == tuple(range(6)):
                    reached.add((j, chi(7, a), t))
                new = j | t
                if new.bit_count() >= 5:
                    total += w
                else:
                    nxt, _ = g.close(new)
                    children = [walk(new, a | b) for b in subsets(nxt ^ live)]
                    total += w * sum(z for z, _ in children)
                    avoidable |= all(ok for _, ok in children)
            possible = weight <= 1 or avoidable
            assert possible or total > 1
            return total, possible

        totals.append(walk(0, 0))
    assert reached == {(0, 1, 7), (7, 1, 24), (7, -1, 40)}
    return sum(c for c, _ in totals), sum(ok for _, ok in totals), len(totals)
