"""Independent-copy herald bounds, gated witness slabs and signed raw output on cubic SAT rings."""

from fractions import Fraction
from math import exp, floor, log, prod

import networkx as nx

from parsimonious_tubes_for_planar_cubic_sat import ClauseTubes


def integer_root(n, k):
    if n < 2 or k == 1:
        return n
    lo, hi = 1, 1 << ((n.bit_length()+k-1)//k)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**k <= n:
            lo = mid
        else:
            hi = mid
    return hi if hi**k == n else lo


def uniform_herald_bound(size, copies, error):
    """Sharp success on arbitrary independent alphabet probes and an unrestricted final test."""
    error = Fraction(error)
    if size < 1 or copies < 1 or not 0 <= error <= 1:
        raise ValueError("invalid alphabet, copy count or total variation allowance")
    need = size*(1-error)
    whole = floor(need)
    frac = need-whole
    if not frac:
        return min(Fraction(1), Fraction(size, max(1, whole)**copies))
    if not whole:
        return Fraction(1)
    a, b = integer_root(frac.numerator, copies), integer_root(frac.denominator, copies)
    if a**copies == frac.numerator and b**copies == frac.denominator:
        return min(Fraction(1), size/(whole+Fraction(a,b))**copies)
    root = exp((log(frac.numerator)-log(frac.denominator))/copies)
    return exp(min(0, log(size)-copies*log(whole+root)))


def independent_overlap(marginals, success):
    size = len(marginals[0])
    cap = Fraction(success)/size
    return sum(min(prod(q[x] for q in marginals), cap) for x in range(size))


def fixed_product_budget(marginals, error):
    """Exact finite acceptance optimum at TV error, computed from the smallest diagonal masses."""
    size = len(marginals[0])
    entries = sorted(prod(q[x] for q in marginals) for x in range(size))
    value, prefix = Fraction(1), Fraction(0)
    for j, entry in enumerate(entries, 1):
        prefix += entry
        need = Fraction(j,size)-error
        if need > 0:
            value = min(value,prefix/need)
    return value


def marked_layers(length, depth):
    return range(depth//2+1, length+1, depth+1)


class IndependentCells:
    """A three-connected polyhedron with exactly one independent fair bit per old white site."""

    def __init__(self, host):
        host = tuple(tuple(r) for r in host)
        self.count = r = len(host)
        uses = {v: iter(range(4*(v-1)+1, 4*(v-1)+4)) for v in range(1,r+1)}
        rows = []
        self.readout = {}
        self.cells = []
        for v in range(1,r+1):
            a,b,c,s = range(4*(v-1)+1, 4*v+1)
            rows.extend(((a,b,s),(b,c,s),(c,a,s)))
            self.readout.update({a:(None,0), b:(None,0), c:(None,0), s:(None,1)})
        for j,row in enumerate(host):
            boundary = iter(next(uses[v]) for v in row)
            first = 4*r+5*j
            numbers = tuple(range(first+1,first+6))
            # Delete bit 0 from the cyclic six-panel. Its two surviving residue classes differ.
            for pos,v in enumerate(numbers,1):
                if pos % 3:
                    self.readout[v] = (j,int(pos % 3 == 2))
                else:
                    self.readout[v] = (None,0)
            white = []
            for i in range(6):
                rule = []
                for k in ((i-t)%6 for t in range(3)):
                    rule.append(first+k if k else next(boundary))
                white.append(len(rows))
                rows.append(tuple(rule))
            self.cells.append(tuple(white))
        self.rows = tuple(rows)
        assert len(self.rows) == 9*r
        assert all(next(it,None) is None for it in uses.values())

    def bits(self, choices):
        return tuple(bit ^ (choices[c] if c is not None else 0)
                     for c,bit in (self.readout[v] for v in range(1,len(self.rows)+1)))


class RingCircuit:
    """Local binary cat pieces and exact-one checks with the actual incidence as the gate graph."""

    def __init__(self, cells, length, segment):
        if length < 1 or segment < 1:
            raise ValueError("positive layer and segment lengths required")
        self.cells = cells
        self.source = ClauseTubes(cells.rows,length)
        self.length = length
        self.segment = segment
        self.n = n = len(self.source.rows)
        self.graph = nx.Graph((abs(v), n+1+j) for j,row in enumerate(self.source.rows) for v in row)
        self.bit = cells.readout.copy()
        self.groups = []
        self.group_of = {}
        self.starts = []
        for c,white in enumerate(cells.cells):
            areas = [set()]
            self.starts.append(len(self.groups))
            base = areas[0]
            for j in white:
                row = cells.rows[j]
                base.update(row)
                for start in range(0,length,segment):
                    area = base if start == 0 else set()
                    for ell in range(start,min(length,start+segment)):
                        ring = self.source.rings[j][ell]
                        area.update(ring)
                        area.update(n+1+j*(3*length+1)+3*ell+i for i in range(3))
                        for new,old in zip(ring,row):
                            self.bit[new] = self.bit[old]
                    if start:
                        areas.append(area)
            for area in areas:
                changed = sorted(v for v in area if v <= n and self.bit[v][0] is not None)
                assert changed and all(self.bit[v][0] == c and v not in self.group_of for v in changed)
                group_id = len(self.groups)
                self.group_of.update(dict.fromkeys(changed,group_id))
                self.groups.append((c,frozenset(area),tuple(changed)))
        for j,layers in enumerate(self.source.rings):
            for ring in layers:
                for new,old in zip(ring,cells.rows[j]):
                    self.bit.setdefault(new,self.bit[old])
        self.tree_gates = self._schedule()
        self.read_gates = self._check_schedule()

    def _schedule(self):
        layers = []
        occupied = set()
        for c,area,changed in self.groups:
            assert not occupied.intersection(area)
            occupied.update(area)
            root = changed[0]
            graph = self.graph.subgraph(area)
            assert nx.is_connected(graph)
            depth = {root:0}
            for v,children in nx.bfs_successors(graph,root):
                for k,w in enumerate(children):
                    depth[w] = depth[v]+1
                    index = 3*depth[v]+k
                    while len(layers) <= index:
                        layers.append([])
                    layers[index].append((v,w))
        return tuple(tuple(level) for level in layers)

    def _check_schedule(self):
        # Edge-colour greedily at maximum degree three: each edge sees at most four earlier colours.
        used = {v:set() for v in self.graph}
        gates = [[] for _ in range(5)]
        for j,row in enumerate(self.source.rows):
            w = self.n+1+j
            for i,v in enumerate(row):
                k = next(k for k in range(5) if k not in used[v] and k not in used[w])
                gates[k].append((v,w,i))
                used[v].add(k)
                used[w].add(k)
        return tuple(tuple(g) for g in gates)

    def branch(self, choices):
        """Data bits after H on each root, reversible fanout, private cleanup and sign offsets."""
        return tuple(base ^ (choices[self.group_of[v]] if v in self.group_of else 0)
                     for v,(c,base) in ((v,self.bit[v]) for v in range(1,self.n+1)))

    def probe_groups(self,depth):
        """Each group has one output per private bit. All single-site cones are pairwise disjoint."""
        groups = []
        for layer in marked_layers(self.length,depth):
            for port in range(6):
                out = []
                for c, white in enumerate(self.cells.cells):
                    ring = self.source.rings[white[port]][layer-1]
                    v = next(v for v in ring if self.bit[v][0] == c)
                    out.append(v)
                groups.append(tuple(out))
        return groups

    def syndrome(self,bits):
        return tuple(int(sum(bits[v-1] for v in row) != 1) for row in self.source.rows)

    def corrections(self,syndrome):
        """Prefix XOR of the recorded literal disagreement flags, relative to each base phase."""
        correction = [0]*len(self.groups)
        for c, white in enumerate(self.cells.cells):
            for j in white:
                phase = 0
                for start in range(self.segment,self.length,self.segment):
                    first_row = j*(3*self.length+1)+3*start
                    flags = syndrome[first_row:first_row+3]
                    assert sum(flags) in (0,2)
                    phase ^= any(flags)
                    ring = self.source.rings[j][start]
                    v = next(v for v in ring if v in self.group_of)
                    correction[self.group_of[v]] = int(phase)
        return correction

    @property
    def interaction_depth(self):
        # Forward fanout, its inverse and a five-matching flag collection and its cleanup. Site-local gates are free.
        return 2*(len(self.tree_gates)+len(self.read_gates))
