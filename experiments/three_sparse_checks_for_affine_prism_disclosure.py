"""Compile a marked affine phase to one wire in a degree-three binary check matrix.

Positions are zero-based. A row is the tuple of its nonzero coordinates.
No sample of an affine file and no representative of a syndrome is used to
build the checks. The lift functions are for the theorem and its replay.
"""

from collections import deque
from dataclasses import dataclass
from functools import cached_property

from tagged_rings_for_exact_affine_prism_switches import parity, sites


@dataclass(frozen=True)
class Checks:
    size: int
    marker: int
    t: int
    rows: tuple
    ones: tuple

    @cached_property
    def degrees(self):
        degrees = bytearray(self.size)
        for row in self.rows:
            if len(row) != len(set(row)):
                raise ValueError("a coordinate occurs twice in a check")
            for j in row:
                degrees[j] += 1
        return degrees

    def syndrome(self, x):
        return tuple(i for i, row in enumerate(self.rows) if sum(x[j] for j in row) & 1)


class TernaryLift:
    def __init__(self, size, checks, offset, syndrome):
        if (size < 8 or size % 8 or len(checks) > size or not offset
                or syndrome < 0 or syndrome >> len(checks)
                or any(x <= 0 or x >> size for x in (*checks, offset))):
            raise ValueError("positive checks, at most B rows, B positive divisible by eight")
        self.size, self.offset = size, offset
        constraints = (*checks, offset)
        r = len(checks)
        degree = [0]*size
        for h in constraints:
            for j in sites(h):
                degree[j] += 1
        aux = 1 + sum(max(0, h.bit_count()-3) for h in checks)
        aux += max(0, offset.bit_count()-2)
        rep = max(max(degree), 16+(128*aux+size-1)//size)
        self.rep, self.aux = rep, aux
        self.base = size*rep
        self.unpadded = self.base+aux
        self.n = self.base+8*aux+size
        # Use the first free occurrence in each path for each incidence.
        alloc = [i*rep for i in range(size)]
        finals, running = [], []
        for i, row in enumerate(constraints):
            ports = []
            for j in sites(row):
                ports.append(alloc[j])
                alloc[j] += 1
            if i == r:
                ports.append(self.base)
            walk = iter(ports)
            a = next(walk)
            for _ in range(max(0, len(ports)-3)):
                b = next(walk)
                c = self.base+1+len(running)
                running.append((a,b,c))
                a = c
            finals.append((a,*walk))
        assert len(running)+1 == aux
        self.running = running
        self.core = tuple(finals + running + [
            (j-1, j) for j in range(self.base) if j % rep])
        self.ones = tuple(sites(syndrome))
        assert len(self.core) == self.unpadded-size+r

    @cached_property
    def sparse(self):
        pins = tuple((i,) for i in range(self.unpadded, self.n))
        return Checks(self.n, self.base, self.n//8, self.core+pins, self.ones)

    def source_lift(self, x):
        if x < 0 or x >> self.size:
            raise ValueError("outside the source")
        z = bytearray(self.unpadded)
        for j in sites(x):
            z[j*self.rep:(j+1)*self.rep] = bytes([1])*self.rep
        z[self.base] = parity(x & self.offset)
        for a,b,c in self.running:
            z[c] = z[a] ^ z[b]
        return z

    def sparse_word(self, x):
        return self.source_lift(x)+bytearray(self.n-self.unpadded)

    @cached_property
    def regular(self):
        # Double the unpadded system. Allocate three independent zero taps per cell.
        n = self.unpadded
        m = len(self.core)
        degree = Checks(n, self.base, 0, self.core, ()).degrees
        assert degree[self.base] == 1 and max(degree) <= 3
        groups = 2*m+n-sum(degree)
        assert 0 < groups <= n+self.size
        total = 7*self.n
        end = 2*n + 5*groups
        assert end+3 <= total
        taps = iter(2*n+5*i+j for i in range(groups) for j in range(3))
        rows = []
        for shift in (0,n):
            for row in self.core:
                rows.append(tuple(a+shift for a in row)
                            + tuple(next(taps) for _ in range(3-len(row))))
        for j,d in enumerate(degree):
            for _ in range(3-d):
                rows.append((j,n+j,next(taps)))
        assert next(taps,None) is None
        for a in range(2*n,end,5):
            u,v = a+3,a+4
            rows.extend([(a,u,v),(a+1,u,v),(a+2,u,v),(a,a+1,a+2)])
        for j in range(total-end):
            rows.append(tuple(end+(j+s)%(total-end) for s in range(3)))
        assert len(rows) == total
        signs = self.ones + tuple(m+i for i in self.ones)
        return Checks(total, self.base, total//28, tuple(rows), signs)

    def regular_word(self, x):
        z = self.source_lift(x)
        return z+z+bytearray(7*self.n-2*len(z))


def shell_vote(vertices, columns, marked, t, syndrome):
    """At column degree two one marked bit uses a single search and 2t parity cuts.

    A column is a tuple of its row indices. An extra vertex supplies the
    missing endpoint of each column of weight one. Syndrome is a bit mask.
    """
    if t == 0:
        return 0, 0
    g = [[] for _ in range(vertices+1)]
    endpoints = ()
    for j, col in enumerate(columns):
        if not col:
            continue
        a,b = col if len(col)==2 else (col[0],vertices)
        if j == marked:
            endpoints = (a,b)
        else:
            g[a].append(b)
            g[b].append(a)
    if not endpoints:
        raise ValueError("unprotected isolated marked bit")
    a,b = endpoints
    depths = [2*t]*(vertices+1)
    depths[a] = 0
    todo = deque([a])
    while todo:
        v = todo.popleft()
        for u in g[v]:
            if depths[u] > depths[v]+1:
                depths[u] = depths[v]+1
                todo.append(u)
    if depths[b] < 2*t:
        raise ValueError("short odd kernel word")
    signal = [0]*(2*t)
    for i in sites(syndrome | (parity(syndrome)<<vertices)):
        if depths[i] < 2*t:
            signal[depths[i]] ^= 1
    tally = bit = 0
    for s in signal:
        bit ^= s
        tally += bit
    return int(tally > t), tally
