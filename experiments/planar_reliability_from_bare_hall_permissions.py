"""Recover the two marked ribbon corners and sample informative public square matchings."""

from fractions import Fraction

from blind_hall_coverage_on_a_fixed_square_support import square_blocks
from blind_square_completions_on_components_of_four_vertices import edge_mask, missing_edges


def orbits(succ):
    if sorted(succ) != list(range(len(succ))):
        raise ValueError("expected a permutation of all darts")
    indices = [-1]*len(succ)
    groups = []
    for v in range(len(succ)):
        if indices[v] < 0:
            group = []
            while indices[v] < 0:
                indices[v] = len(groups)
                group.append(v)
                v = succ[v]
            groups.append(tuple(group))
    return groups,indices


def square_ports(n):
    if n < 9 or n % 8 != 1:
        raise ValueError("expected the registered square board of side 8m+1")
    blocks = square_blocks((n-1)//8)
    return [i for rows,_ in blocks for i in rows], [j for _,cols in blocks for j in cols]


def write_corners(rotations, first, second):
    """Writer only. Each original edge has darts 2e, 2e+1; a corner follows its dart."""
    size = sum(map(len,rotations))
    if size == 0 or size%2 or first == second or not 0 <= min(first,second) <= max(first,second) < size:
        raise ValueError("expected two different marked darts")
    rho = [-1]*size
    for cycle in rotations:
        for i,j in zip(cycle, cycle[1:]+cycle[:1],strict=True):
            rho[i] = j
    orbits(rho)
    # Each added isolated edge has two singleton vertex rotations. Its coin is free.
    rho.extend(range(size,size+(-size)%8))
    n = len(rho)+1
    rows, cols = square_ports(n)
    pairs = [(rows[rho[d]],cols[d]) for d in range(len(rho)) if d not in (first,second)]
    pairs.extend(((n-1,cols[second]),(rows[rho[second]],n-1)))
    return n, ((1 << n**2)-1) ^ edge_mask(n,pairs)


def contracted(vertices, edges, source, sink, states, *, keep_loops=False):
    """Pin stored edges open/closed and return the residual graph, keeping parallel choices."""
    parent = list(range(vertices))
    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    for (u,v),state in zip(edges,states):
        if state:
            parent[find(v)] = find(u)
    residual = [(find(u),find(v)) for u,v in edges[len(states):] if keep_loops or find(u) != find(v)]
    return vertices,residual,find(source),find(sink)


def possible(vertices,edges,source,sink):
    near = [[] for _ in range(vertices)]
    for u,v in edges:
        near[u].append(v)
        near[v].append(u)
    reached = {source}
    pending = [source]
    while pending:
        u = pending.pop()
        for v in near[u]:
            if v not in reached:
                reached.add(v)
                pending.append(v)
    return sink in reached


def dyadic_bits(ratio):
    """Least nonnegative bit count b with 2**b >= the positive rational ratio."""
    ratio = Fraction(ratio)
    bits = max(0, ratio.numerator.bit_length() - ratio.denominator.bit_length())
    return bits + int((ratio.denominator << bits) < ratio.numerator)


def connected_edge_state(vertices, edges, source, sink, rng, estimator, epsilon):
    """Sample the labelled fair edge bits conditional on a terminal connection."""
    if not 0 < epsilon < 1:
        raise ValueError("epsilon must lie strictly between zero and one")
    if not possible(vertices,edges,source,sink):
        return None
    if not edges:
        return 0
    epsilon = Fraction(epsilon)
    prefix = []
    bits = dyadic_bits(8*len(edges)/epsilon)
    delta = epsilon/(16*len(edges))
    while len(prefix) < len(edges):
        branches = [contracted(vertices,edges,source,sink,prefix+[b]) for b in (0,1)]
        valid = [possible(*graph) for graph in branches]
        if not any(valid):
            raise ValueError("lost a feasible conditioned prefix")
        if not all(valid):
            prefix.append(int(valid[1]))
            continue
        weights = []
        for graph in branches:
            if graph[2] == graph[3]:
                weights.append(Fraction(1))
            else:
                estimate = Fraction(estimator(*graph,delta,delta))
                weights.append(max(Fraction(0),min(Fraction(1),estimate)))
        total = sum(weights)
        ratio = weights[1]/total if total else Fraction(1,2)
        prefix.append(int(rng.getrandbits(bits)*ratio.denominator < (1 << bits)*ratio.numerator))
    return sum(b << e for e,b in enumerate(prefix))


class BareHallReliability:
    def __init__(self, n, permissions):
        self.n = n
        self.rows,self.cols = square_ports(n)
        self.h = len(self.rows)//2
        raw = tuple(missing_edges(n,permissions))
        by_row,by_col = dict(raw),{j:i for i,j in raw}
        if len(raw) != n-1 or len(by_row) != n-1 or len(by_col) != n-1:
            raise ValueError("the raw input must consist of one near-perfect matching")
        self.by_col = by_col
        self.source_row, = set(range(n))-set(by_row)
        source_col, = set(range(n))-set(by_col)
        tip = n-1
        self.constant = None
        self.reason = None
        if self.source_row == tip or source_col == tip:
            self.constant = 1
            return
        if by_row[tip] == tip:
            self.constant = 0
            return
        row_dart = {r:d for d,r in enumerate(self.rows)}
        col_dart = {c:d for d,c in enumerate(self.cols)}
        first,second = col_dart[source_col],col_dart[by_row[tip]]
        restored = dict(by_col)
        restored[source_col] = self.source_row
        restored[by_row[tip]] = by_col[tip]
        self.rho = tuple(row_dart[restored[c]] for c in self.cols)
        self.corners = first,second
        verts,idx = orbits(self.rho)
        faces,face = orbits([d^1 for d in self.rho])
        self.vertices = len(verts)
        self.edges = [(idx[2*e],idx[2*e+1]) for e in range(self.h)]
        self.source,self.sink = idx[first],idx[second]
        comp = list(range(len(verts)))
        def root(v):
            while comp[v] != v:
                comp[v] = comp[comp[v]]
                v = comp[v]
            return v
        for u,v in self.edges:
            comp[root(v)] = root(u)
        components = len({root(v) for v in range(len(verts))})
        self.twice_genus = 2*components - len(verts) + self.h - len(faces)
        if root(self.source) != root(self.sink):
            self.constant = 0
        elif self.twice_genus:
            self.reason = "positive-genus recovered rotation"
        elif face[first] != face[second]:
            self.reason = "marked corners on different recovered faces"

    def same_boundary(self, states):
        if self.constant is not None:
            return bool(self.constant)
        first,second = self.corners
        d = first
        while True:
            d = self.rho[d]
            d ^= states >> (d//2) & 1
            if d == first or d == second:
                return d == second

    def named(self, states):
        """Follow the physical alternating path; a successful word has exactly n+1 sites."""
        if states < 0 or states.bit_length() > self.h:
            raise ValueError("expected one permutation choice per square")
        selected = {r:self.cols[d ^ (states >> (d//2) & 1)] for d,r in enumerate(self.rows)}
        row = self.source_row
        reached,columns = {row},set()
        while row in selected:
            col = selected[row]
            if col not in self.by_col:
                return None
            columns.add(col)
            row = self.by_col[col]
            if row in reached:
                raise ValueError("repeated row on an exposed alternating path")
            reached.add(row)
        word = sum(1 << i for i in reached) | sum(1 << (self.n+j) for j in range(self.n) if j not in columns)
        return edge_mask(self.n,selected.items()),word

    def estimate_mass(self, estimator, relative_error=0.01, failure=0.01):
        if self.reason:
            raise ValueError(self.reason)
        if self.constant is not None:
            return self.constant
        if self.source == self.sink:
            return 1
        return estimator(self.vertices,self.edges,self.source,self.sink,relative_error,failure)

    def conditioned(self, rng, estimator, epsilon=0.01):
        """Total-variation driver. Estimator takes (v,edges,s,t,relative_error,failure)."""
        if not 0 < epsilon < 1:
            raise ValueError("epsilon must lie strictly between zero and one")
        if self.reason:
            raise ValueError(self.reason)
        if self.constant is not None:
            return self.named(rng.getrandbits(self.h)) if self.constant else None
        state = connected_edge_state(self.vertices,self.edges,self.source,self.sink,rng,estimator,epsilon)
        return None if state is None else self.named(state)
