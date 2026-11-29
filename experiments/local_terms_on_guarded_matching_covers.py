"""Finite signed covers and exact local data for the weighted guarded-matching Hamiltonian."""

from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

from physical_gibbs_comparisons_on_signed_matching_sources import guarded_three_contact_source
from rounding_partly_active_guarded_matchings import GuardInteractions


def cover_offsets(row_type, planted):
    negative = tuple((row_type >> i) & 1 for i in range(3))
    return (negative[0], 1 ^ negative[1], int(row_type == 0)) if planted else (0, 0, int(row_type == 0))


def incidence_cover(repeats, sheets, planted, rng=None):
    """One permutation from each clause fiber to each of its three variable fibers."""
    if repeats < 1 or sheets < 2 or sheets % 2 or (rng is None and sheets != 2):
        raise ValueError("use an even fiber, with an RNG unless it is the two-sheet control")
    result = []
    for j in range(8 * repeats):
        row = []
        for offset in cover_offsets(j, planted):
            if rng is None:
                values = [t ^ offset for t in range(sheets)]
            elif planted:
                values = [0] * sheets
                for b in range(2):
                    group = list(range(b ^ offset, sheets, 2))
                    rng.shuffle(group)
                    values[b::2] = group
            else:
                values = list(range(sheets))
                rng.shuffle(values)
            row.append(values)
        result.append(row)
    return result


def source_clauses(cover):
    sheets = len(cover[0][0])
    return tuple(tuple((1 - 2 * ((j >> i) & 1)) * (1 + i * sheets + row[i][t])
                       for i in range(3)) for j, row in enumerate(cover) for t in range(sheets))


def loss_histogram(rows, variables):
    return Counter(sum(not any((word >> (abs(v)-1) & 1) == (v > 0) for v in row)
                       for row in rows) for word in range(1 << variables))


def opposed_literal_word(rows, variables):
    """Solve for opposite first/second literals and verify the original clauses."""
    graph = [[] for _ in range(variables)]
    for a,b,_ in rows:
        u,v = abs(a)-1,abs(b)-1
        shift = 1 ^ int(a < 0) ^ int(b < 0)
        graph[u].append((v,shift))
        graph[v].append((u,shift))
    bits = {}
    for start in range(variables):
        if start in bits:
            continue
        bits[start] = 0
        work = [start]
        for u in work:
            for v,shift in graph[u]:
                value = bits[u] ^ shift
                if v in bits:
                    if bits[v] != value:
                        return None
                else:
                    bits[v] = value
                    work.append(v)
    if not all(any(bits[abs(v)-1] == (v > 0) for v in row) for row in rows):
        raise ArithmeticError("signed propagation returned a failing old word")
    return sum(b << v for v,b in bits.items())


@dataclass(frozen=True)
class Contact:
    binary: int
    packet: int
    position: int
    sign: int
    weight: int

    def mismatch(self, a, b):
        return a ^ self.sign ^ int(b == self.position)


class LocalGuardLaw:
    """Named vertices internally, unique intrinsic ports for rooted comparisons."""

    def __init__(self, rows, variables):
        parent = guarded_three_contact_source(rows, variables)
        factors = GuardInteractions(parent)
        self.guards = set(factors.clause_guards)
        self.colors = {v: (2, int(v in self.guards)) for v in factors.source.shared}
        packet_offset = parent.width
        for p, packet in enumerate(factors.source.packets, packet_offset):
            self.colors[p] = (3, *(sign for _,sign in packet))
        wire_ports = {}
        packet_ids = {tuple(i + 1 for i,_ in packet): p
                      for p,packet in enumerate(factors.source.packets)}
        for name, leaves in factors.wires.items():
            group = parent.copies[name]
            for a,b,z in zip(group,group[1:] + group[:1],leaves,strict=True):
                p = packet_ids[tuple(sorted((a,b,z)))]
                wire_ports[a-1,p] = 1
                wire_ports[b-1,p] = 2
        self.pairs = {}
        self.adjacency = {v: [] for v in self.colors}
        for v,p,pos,sign,w in factors.interactions():
            u = p + packet_offset
            c = Contact(v,u,pos,sign,w)
            self.pairs[v,u] = c
            port = wire_ports.get((v,p),0)
            self.adjacency[v].append((port,pos,sign,w,u))
            self.adjacency[u].append((pos,port,sign,w,v))
        for row in self.adjacency.values():
            row.sort()
            if len(set(a for a,*_ in row)) != len(row):
                raise ArithmeticError("repeated local port")
        self.coefficients = {root: c.weight for root,c in self.pairs.items()}
        self.coefficients.update({(v,): 1 for v in self.guards})

    def rooted_view(self, roots, radius):
        """Induced ball with complete port/sign/weight stubs at its boundary."""
        if radius < 0:
            raise ValueError("radius must be nonnegative")
        order = list(roots)
        index = {v:i for i,v in enumerate(order)}
        lo = 0
        for _ in range(radius):
            hi = len(order)
            for v in order[lo:hi]:
                for *_,u in self.adjacency[v]:
                    if u not in index:
                        index[u] = len(order)
                        order.append(u)
            lo = hi
        return (len(roots),tuple((self.colors[v],tuple((a,b,sign,w,index.get(u,-1))
                                  for a,b,sign,w,u in self.adjacency[v])) for v in order))

    def histograms(self, radius):
        """Return ordinary multiplicities and exact coefficient mass for each rooted type."""
        counts, weights = Counter(), Counter()
        for root,w in self.coefficients.items():
            key = self.rooted_view(root,radius)
            counts[key] += 1
            weights[key] += w
        return counts,weights

    def boundary(self, inside):
        return {u for v in inside for *_,u in self.adjacency[v] if u not in inside}

    def _factor(self, v, a, u, b, beta):
        if self.colors[v][0] == 3:
            v,a,u,b = u,b,v,a
        c = self.pairs[v,u]
        return 1 << (beta * c.weight * (1 - c.mismatch(a,b)))

    def tree_marginal(self, root, inside, pins, beta=256):
        """Exact root disagreement in a connected acyclic piece with its entire boundary fixed."""
        inside = set(inside)
        if root not in self.coefficients or not set(root) <= inside or set(pins) != self.boundary(inside):
            raise ValueError("supply a term, its connected interior, and the exact exterior boundary")
        if type(beta) is not int or beta < 0 or any(
                type(b) is not int or not 0 <= b < self.colors[v][0] for v,b in pins.items()):
            raise ValueError("invalid inverse temperature or exterior value")
        weights = {}
        parent = {v: None for v in root}
        stack = list(root)
        for v in stack:
            for *_,u in self.adjacency[v]:
                if u not in inside or parent[v] == u or (v in root and u in root):
                    continue
                if u in parent:
                    raise ValueError("the requested piece contains a cycle")
                parent[u] = v
                stack.append(u)
        if len(parent) != len(inside):
            raise ValueError("disconnected interior")
        for v in reversed(stack):
            weights[v] = []
            for a in range(self.colors[v][0]):
                mass = 1 << (beta * int(v in self.guards and a == 1))
                for *_,u in self.adjacency[v]:
                    if u in pins:
                        mass *= self._factor(v,a,u,pins[u],beta)
                    elif parent.get(u) == v:
                        mass *= sum(x * self._factor(v,a,u,b,beta) for b,x in enumerate(weights[u]))
                weights[v].append(mass)
        if len(root) == 1:
            return Fraction(weights[root[0]][0],sum(weights[root[0]]))
        v,u = root
        c = self.pairs[root]
        masses = Counter()
        for a,b in product(range(2),range(3)):
            masses[c.mismatch(a,b)] += weights[v][a] * weights[u][b] * self._factor(v,a,u,b,beta)
        return Fraction(masses[1],sum(masses.values()))


class MacroCover:
    """Colored incidence matchings, the ordered guard cycle, and a hub at the batch tails."""

    def __init__(self, cover):
        self.cover = cover
        self.sheets = len(cover[0][0])
        self.batches = len(cover) + 3
        self.hub = self.sheets * self.batches
        self.edges = []
        self.adjacency = [[] for _ in range(self.hub+1)]
        for j,row in enumerate(cover):
            for i,mapping in enumerate(row):
                for t,s in enumerate(mapping):
                    self._add((j+3)*self.sheets+t, i*self.sheets+s)
        self.old_edges = len(self.edges)
        for v in range(self.hub):
            self._add(v,(v+1) % self.hub)
        for v in range(self.sheets-1,self.hub,self.sheets):
            self._add(v,self.hub)

    def _add(self, u, v):
        eid = len(self.edges)
        self.edges.append((u,v))
        self.adjacency[u].append(eid)
        self.adjacency[v].append(eid)

    def ball(self, starts, radius, *, skip=None, old_only=False):
        dist = {v:0 for v in starts}
        queue = deque(dist)
        while queue:
            v = queue.popleft()
            if radius is not None and dist[v] >= radius:
                continue
            for eid in self.adjacency[v]:
                if eid == skip or (old_only and eid >= self.old_edges):
                    continue
                a,b = self.edges[eid]
                u = a ^ b ^ v
                if u not in dist:
                    dist[u] = dist[v]+1
                    queue.append(u)
        return dist

    def short_old_edges(self, girth_floor):
        """Old edges lying on an augmented cycle of length at most the supplied floor."""
        return [e for e,(a,b) in enumerate(self.edges[:self.old_edges])
                if b in self.ball((a,),girth_floor-1,skip=e)]

    def _switch(self, e, f):
        s = self.sheets
        if e//s != f//s:
            raise ValueError("different incidence types")
        j,i = divmod(e//s,3)
        a,b = self.edges[e]
        c,d = self.edges[f]
        self.adjacency[b].remove(e)
        self.adjacency[d].remove(f)
        self.adjacency[b].append(f)
        self.adjacency[d].append(e)
        self.edges[e],self.edges[f] = (a,d),(c,b)
        mapping = self.cover[j][i]
        mapping[e % s],mapping[f % s] = mapping[f % s],mapping[e % s]

    def repair(self, g, planted):
        """Remove short cycles by typed switches, then connect the original incidence graph."""
        if not 2 <= g < self.sheets:
            raise ValueError("the fixed guard and hub alone must have girth above the floor")
        cycle_switches = connection_switches = 0
        while True:
            bad = set(self.short_old_edges(g))
            component = None
            if bad:
                e = min(bad)
            else:
                left = set(range(self.hub))
                components = []
                while left:
                    piece = set(self.ball((min(left),),None,old_only=True))
                    components.append(piece)
                    left.difference_update(piece)
                if len(components) == 1:
                    return cycle_switches,connection_switches
                component = min(components,key=len)
                e = next(q for q,(a,_) in enumerate(self.edges[:self.old_edges]) if a in component)
            lo = e // self.sheets * self.sheets
            far_from = self.ball(self.edges[e],g-1)
            def eligible(f):
                a,b = self.edges[f]
                return (f not in bad and a not in far_from and b not in far_from
                        and (not planted or (e-f) % 2 == 0)
                        and (component is None or a not in component))
            f = next((q for q in range(lo,lo+self.sheets) if eligible(q)),None)
            if f is None:
                raise ValueError("this finite cover has no sufficiently distant switching partner")
            self._switch(e,f)
            if bad:
                cycle_switches += 1
            else:
                connection_switches += 1
