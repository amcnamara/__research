"""Verify a supplied graphic column frame and find named cuts in physical XOR evidence."""

from dataclasses import dataclass

from binary_column_base_packing import LinearBasis, dual_units, set_bits


def _vertex_frame(columns, rank, edges):
    if type(rank) is not int or rank < 1 or set(columns) != set(edges):
        raise ValueError("expected positive rank and matching column and edge names")
    if any(type(i) is not int or i < 0 or type(c) is not int or not 0 < c < 1 << rank
           for i,c in columns.items()):
        raise ValueError("expected nonzero binary columns on the stated rank coordinates")
    vertices = {}
    for i in sorted(columns):
        endpoints = edges[i]
        if len(endpoints) != 2 or endpoints[0] == endpoints[1]:
            raise ValueError("a nonzero incidence column needs two distinct endpoints")
        for v in endpoints:
            if v not in vertices:
                vertices[v] = len(vertices)
    if len(vertices) != rank+1:
        raise ValueError("the supplied connected graph must have rank plus one vertices")
    basis = LinearBasis()
    names = [i for i in sorted(columns) if basis.insert(columns[i],len(basis.pivots))]
    if len(names) != rank:
        raise ValueError("the received columns do not have the stated rank")
    units = dual_units([columns[i] for i in names])
    frame = dict.fromkeys(vertices,0)
    for edge, unit in zip(names,units):
        u,v = edges[edge]
        frame[u] ^= unit
        frame[v] ^= unit
    # Every vertex star is now a specified linear combination of the received
    # rows. Checking a full-rank frame and every edge certifies row equivalence.
    check = LinearBasis()
    for v,mask in frame.items():
        check.insert(mask,vertices[v])
    if len(check.pivots) != rank:
        raise ValueError("the supplied graph has a deficient incidence span")
    for i,c in columns.items():
        u,v = edges[i]
        if any(((c & mask).bit_count() & 1) != (w == u or w == v) for w,mask in frame.items()):
            raise ValueError("the supplied endpoints disagree with a named column")
    return frame


def _minimum_cut(vertices, edges):
    """Stoer–Wagner phases for an induced undirected graph with unit named edges."""
    positions = {v:i for i,v in enumerate(vertices)}
    n = len(positions)
    weights = [[0]*n for _ in range(n)]
    for u,v in edges.values():
        if u in positions and v in positions:
            i,j = positions[u],positions[v]
            weights[i][j] += 1
            weights[j][i] += 1
    active = list(range(n))
    groups = [{v} for v in vertices]
    best = None
    while len(active) > 1:
        remaining = list(active)
        adjacency = [0]*n
        previous = None
        while remaining:
            last = max(remaining,key=adjacency.__getitem__)
            remaining.remove(last)
            if not remaining:
                if best is None or adjacency[last] < best[0]:
                    best = adjacency[last],frozenset(groups[last])
                for other in active:
                    if other != previous and other != last:
                        weights[other][previous] += weights[other][last]
                        weights[previous][other] = weights[other][previous]
                groups[previous].update(groups[last])
                active.remove(last)
                break
            previous = last
            for other in remaining:
                adjacency[other] += weights[last][other]
    return best


@dataclass
class GraphicCutCertificate:
    edges: dict
    vertex_rows: dict
    shore: frozenset
    other_shore: frozenset
    boundary: frozenset
    internal: frozenset
    dual: int

    @property
    def distance(self):
        return len(self.boundary)

    def blocks_at_connectivity(self, threshold):
        """Return maximal induced threshold-edge-connected blocks and their internal edge IDs."""
        if type(threshold) is not int or threshold < 1:
            raise ValueError("edge connectivity threshold must be a positive integer")
        pending = [tuple(self.vertex_rows)]
        blocks = []
        while pending:
            vertices = pending.pop()
            if len(vertices) > 1:
                value, shore = _minimum_cut(vertices,self.edges)
                if value < threshold:
                    pending.append(tuple(v for v in vertices if v not in shore))
                    pending.append(tuple(v for v in vertices if v in shore))
                    continue
            blocks.append(frozenset(vertices))
        owner = {v:i for i,block in enumerate(blocks) for v in block}
        internal = frozenset(i for i,(u,v) in self.edges.items() if owner[u] == owner[v])
        return tuple(blocks),internal


def graphic_cut_certificate(columns, rank, edges):
    """Certify an edge-indexed representation for a connected graph, then minimize its cut.

    vertex_rows[v] is the mixed-coordinate dual giving the incidence row at v.
    The minimum cut's dual is the XOR of these masks on shore. Parallel edges
    retain their distinct names throughout.
    """
    edges = {i:tuple(pair) for i,pair in edges.items()}
    frame = _vertex_frame(columns,rank,edges)
    value, shore = _minimum_cut(tuple(frame),edges)
    boundary = frozenset(i for i,(u,v) in edges.items() if (u in shore) != (v in shore))
    dual = 0
    for v in shore:
        dual ^= frame[v]
    if len(boundary) != value or not dual:
        raise ArithmeticError("minimum cut reconstruction failed")
    return GraphicCutCertificate(edges,frame,shore,frozenset(frame)-shore,
                                 boundary,frozenset(edges)-boundary,dual)


def cocircuit_of_size_at_most_two(columns, rank):
    """Return a minimum (named support, dual mask) through size two using only the matrix."""
    if type(rank) is not int or rank < 0 or any(
            type(i) is not int or i < 0 or type(c) is not int or not 0 < c < 1 << rank
            for i,c in columns.items()):
        raise ValueError("expected nonzero binary columns on the stated rank coordinates")
    names = sorted(columns)
    rows = [0]*rank
    for i,name in enumerate(names):
        for j in set_bits(columns[name]):
            rows[j] |= 1 << i
    pivots = LinearBasis()
    for j,row in enumerate(rows):
        if not pivots.insert(row,j):
            raise ValueError("the received rows are dependent")
    # Two units have the same residue modulo row(A) exactly when their sum
    # is a dual support. Retain expressions for recovering the dual word.
    residues, duals = [], []
    first = {}
    pair = None
    for i,name in enumerate(names):
        if i in pivots.pivots:
            row,dual = pivots.pivots[i]
            residue = 0
            for j in set_bits(row ^ (1 << i)):
                residue ^= residues[j]
                dual ^= duals[j]
        else:
            residue,dual = 1 << i,0
        if not residue:
            return frozenset((name,)),dual
        if residue in first:
            if pair is None:
                j = first[residue]
                pair = frozenset((names[j],name)),dual ^ duals[j]
        else:
            first[residue] = i
        residues.append(residue)
        duals.append(dual)
    return pair
