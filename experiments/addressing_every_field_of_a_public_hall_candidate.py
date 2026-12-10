"""Query one original variable from vertex-bit prefix counts without building the host."""

from functools import lru_cache
from math import comb, isqrt

from random_access_five_lane_hall_words import word_size


def last_block(count, index, prefix):
    low, high = 0, count
    while high-low > 1:
        mid = (low+high)//2
        if prefix(mid) <= index:
            low = mid
        else:
            high = mid
    return low


class CandidateBits:
    """The parsimonious lift of any selection of precisely n+1 of the 2n+2 vertices."""

    def __init__(self, n, prefix_count):
        self.side = n
        self.vertices = 2*n+2
        self.prefix = prefix_count
        self.edges = comb(self.vertices, 2)
        self.network_rows = 7*self.edges+1
        self.port_rows = 24*self.network_rows
        if prefix_count(0) != 0 or prefix_count(self.vertices) != n+1:
            raise ValueError("The selection must have exact target cardinality")

    def chosen(self, v):
        return self.prefix(v+1)-self.prefix(v)

    @lru_cache(maxsize=512)
    def edge_inputs(self, e):
        V = self.vertices
        start = lambda a: a*(2*V-a-1)//2
        a = last_block(V-1, e, start)
        b = a+1+e-start(a)
        return self.chosen(a), self.chosen(b)

    @lru_cache(maxsize=512)
    def comparator_inputs(self, k):
        i = (1+isqrt(1+8*k))//2
        j = i-(k-(i-1)*i//2)
        count = self.prefix(i)
        return int(j <= count), int(bool(self.chosen(i)) or j < count)

    @lru_cache(maxsize=512)
    def network_row(self, r):
        if r == self.network_rows-1:
            return (1, 0, 0), (0, 0, 0)
        if r < 3*self.edges:
            e, pos = divmod(r, 3)
            a, b = self.edge_inputs(e)
        else:
            e, pos = divmod(r-3*self.edges, 4)
            a, b = self.comparator_inputs(e)
        z, x, y, t = a & b, a & (1-b), (1-a) & b, int(a == b)
        return (((a, z, x), (1, 0, 0)), ((b, z, y), (1, 0, 0)),
                ((x, y, t), (0, 0, 0)), ((a | b, z, t), (1, 0, 1)))[pos]

    @lru_cache(maxsize=512)
    def wire(self, index):
        """Value, first rank and total occurrence count in first-seen wire order."""
        V, B = self.vertices, self.edges

        def edge_prefix(e):
            return 7*e+(V*min(V, e+1) if e else 0)

        base = edge_prefix(B)
        if index < base:
            e = last_block(B, index, edge_prefix)
            a, b = self.edge_inputs(e)
            start = edge_prefix(e)
            groups = []
            if e == 0:
                groups.append((a, V))
            groups.extend(((a & b, 2), (a & (1-b), 2)))
            if e < V-1:
                groups.append((b, V))
            groups.extend((((1-a) & b, 2), (int(a == b), 1)))
        else:
            regular = B-(V-1)
            last_start = base+12*regular
            if index < last_start:
                k = (index-base)//12
                start = base+12*k
                low_uses, high_uses = 4, 2
            else:
                def final_prefix(m):
                    return (11*m+int(V//2-1 >= V-m)+2*int(V//2 >= V-m)
                            -int(1 >= V-m))
                m = last_block(V-1, index-last_start, final_prefix)
                j = V-1-m
                k = regular+m
                start = last_start+final_prefix(m)
                low_uses = 3+int(j == V//2-1)+2*int(j == V//2)
                high_uses = 2-int(j == 1)
            a, b = self.comparator_inputs(k)
            groups = ((a & b, low_uses), (a & (1-b), 2), ((1-a) & b, 2),
                      (int(a == b), 2), (a | b, high_uses))
        for value, uses in groups:
            if index < start+uses:
                return value, start, uses
            start += uses
        raise ValueError("Abstract occurrence outside the network")

    @lru_cache(maxsize=512)
    def ring(self, row):
        copies = 6*self.network_rows
        if row < copies:
            raw, negatives = self.network_row(row//6)
            a, b, c = raw
            x, y, z = (v ^ neg for v, neg in zip(raw, negatives))
            return y, a, z, b, x, c
        v, _, _ = self.wire((row-copies)//6)
        return 1-v, v, 0, v, v, 0

    def bit(self, site):
        if not 1 <= site <= word_size(self.side):
            raise ValueError("Physical name outside the printed word")
        i = site-1
        m = self.port_rows
        if i < 18*m:
            row, position = divmod(i, 18)
            window, slot = divmod(position, 3)
            return self.ring(row)[(window+slot) % 6]
        if i >= 30*m:
            return 0
        name = (i-18*m)//3
        first = 36*self.network_rows
        if name < first:
            row, pos = divmod(name, 6)
            return self.ring(row)[pos]
        name -= first
        val, start, uses = self.wire(name//20)
        offset = name-20*start
        if offset < 8*uses:
            return (1-val, 0, val, 0)[offset % 4]
        return (1-val, 0, val)[(offset-8*uses) % 3]
