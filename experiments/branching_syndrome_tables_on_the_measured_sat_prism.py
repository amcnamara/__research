"""Recover a tree on actual three-state shore alphabets and sample the complete thermal law."""

from collections import Counter, defaultdict, deque
from heapq import heapify, heappop, heappush

from canceling_unobserved_star_components_in_activity_polynomials import fundamental, indices
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from readout_frontier import basis_insert
from shore_syndrome_intersections_on_numbered_sat_prisms import (
    MeasuredShoreReference, ShoreAlphabet, ShoreCounts,
)
from signed_thermal_fibers_of_disjoint_star_dependencies import reduce_row
from trellis_for_affine_path_evidence import row_graph


def acquired_coordinates(columns):
    """Choose independent original spin columns, before restricting to a shore."""
    basis = {}
    for col in columns:
        if not col:
            continue
        rest, code = reduce_row(col, basis)
        if rest:
            basis[rest.bit_length()-1] = (rest, code ^ (1<<len(basis)))

    def encode(value):
        rest, code = reduce_row(value, basis)
        if rest:
            raise ValueError("syndrome outside the physical spin-column space")
        return code
    return encode


def elimination_order(graph):
    """Reverse maximum cardinality search, always checked by the subsequent rank pass."""
    labels = dict.fromkeys(graph,0)
    # In a triangle with pendant paths, leave the branching vertex to the end.
    heap = [(0,-len(graph[v]),v) for v in graph]
    heapify(heap)
    order = []
    while heap:
        _,_,v = heappop(heap)
        if v not in labels:
            continue
        del labels[v]
        order.append(v)
        for u in graph[v]:
            if u in labels:
                labels[u] += 1
                heappush(heap,(-labels[u],-len(graph[u]),u))
    return order[::-1]


def acquired_tree(supports):
    """Postorder binary joins. Group letters at their first incident check."""
    _, graph = row_graph(supports)
    order = elimination_order(graph)
    position = {v:i for i,v in enumerate(order)}
    buckets = defaultdict(deque)
    joins = []
    m = len(supports)
    for i,mask in enumerate(supports):
        v = min(indices(mask),key=position.get,default=None)
        buckets[v].append((i,mask))
    for v in [*order,None]:
        bucket = buckets[v]
        if not bucket:
            continue
        while len(bucket) > 1:
            i,s = bucket.popleft()
            j,t = bucket.popleft()
            bucket.append((m+len(joins), s|t))
            joins.append((i,j))
        if v is not None:
            top,mask = bucket.pop()
            mask &= ~(1<<v)
            w = min(indices(mask),key=position.get,default=None)
            buckets[w].append((top,mask))
    if len(joins) != m-1:
        raise ArithmeticError("incomplete elimination tree")
    return tuple(joins)


def restricted_basis(vectors, allowed):
    """Intersect the span with a coordinate subspace. Projection alone would be unsound."""
    private, shared = {}, {}
    for x in vectors:
        while x & ~allowed:
            p = (x & ~allowed).bit_length()-1
            if p not in private:
                private[p] = x
                break
            x ^= private[p]
        else:
            basis_insert(shared,x)
    return shared


class Boundaries:
    """Calculate each cut span within the coordinates shared across the actual cut."""

    def __init__(self, labels, order):
        n = len(labels)
        inside = [a|b|c for a,b,c in labels]
        self.joins = acquired_tree(inside) if order is None else tuple(order)
        live = set(range(n))
        for i,j in self.joins:
            if i == j or i not in live or j not in live:
                raise ValueError("each merge requires two distinct currently live subtrees")
            live.remove(i)
            live.remove(j)
            live.add(len(inside))
            inside.append(inside[i]|inside[j])
        if len(live) != 1:
            raise ValueError("the merge list must yield a single tree")
        outside = [0]*len(inside)
        for node in reversed(range(n,len(inside))):
            i,j = self.joins[node-n]
            outside[i] = outside[node] | inside[j]
            outside[j] = outside[node] | inside[i]
        bottom = [restricted_basis(row,outside[i]) for i,row in enumerate(labels)]
        for i,j in self.joins:
            bottom.append(restricted_basis((*bottom[i].values(),*bottom[j].values()),
                                           outside[len(bottom)]))
        top = [None]*len(inside)
        top[-1] = {}
        for node in reversed(range(n,len(top))):
            i,j = self.joins[node-n]
            for k,sib in ((i,j),(j,i)):
                top[k] = restricted_basis((*top[node].values(),*bottom[sib].values()),inside[k])
        self.top = top
        self.widths = []
        for a,b in zip(top,bottom,strict=True):
            common = len(a)
            basis = b.copy()
            for x in a.values():
                common -= int(basis_insert(basis,x))
            self.widths.append(common)
        self.width = max(self.widths)

    def admits(self,node,key):
        return not basis_insert(self.top[node].copy(),key)


class BranchShore(ShoreAlphabet):
    """All three labelled options are retained, even on an affine plane missing its fourth point."""

    def __init__(self, law, old, fiber, limit, order=None):
        super().__init__(law,old,fiber)
        encode = acquired_coordinates(fiber.columns)
        labels = [tuple(map(encode,row)) for row in self.labels]
        basis,_ = fundamental(v for row in labels for v in row)
        residual, support = reduce_row(encode(self.target),basis)
        self.order = order
        self.count = 0
        if residual:
            return
        cuts = self.cuts = Boundaries(labels,order)
        self.width = cuts.width
        self.order = cuts.joins
        if self.width > limit:
            raise ValueError("the recovered tree exceeds the requested syndrome width")
        # Choose a linear origin. It need not be a valid digit at every leaf.
        shifts = [0]*len(labels)
        for i in indices(support):
            shifts[i//3] ^= labels[i//3][i%3]
        self.translated = [tuple(v^s for v in row) for row,s in zip(labels,shifts,strict=True)]
        self.tables = [Counter(x for x in row if cuts.admits(i,x))
                       for i,row in enumerate(self.translated)]
        for i,j in self.order:
            parent = len(self.tables)
            out = Counter()
            for a,x in self.tables[i].items():
                for b,y in self.tables[j].items():
                    if cuts.admits(parent,a^b):
                        out[a^b] += x*y
            self.tables.append(out)
        self.count = self.tables[-1][0]
        if any(len(table)>1<<width for table,width in zip(self.tables,cuts.widths,strict=True)):
            raise ArithmeticError("too many reachable sums for this cut")

    def unrank(self,index):
        if not 0 <= index < self.count:
            raise ValueError("out of range ground index")
        word = self.old
        n = len(self.labels)
        pending = [(len(self.tables)-1,0,index)]
        while pending:
            node,key,at = pending.pop()
            if node < n:
                choices = [x for v,x in zip(self.translated[node],self.fills[node],strict=True) if v == key]
                word |= choices[at] << (self.n+12*node)
                continue
            i,j = self.order[node-n]
            for a,x in self.tables[i].items():
                y = self.tables[j][key^a]
                if at < x*y:
                    pending.extend(((i,a,at//y),(j,key^a,at%y)))
                    break
                at -= x*y
            else:
                raise ArithmeticError("missing child sum")
        return word


class BranchCounts(ShoreCounts):
    shore_type = BranchShore


class BranchReference(MeasuredShoreReference):
    counter = BranchCounts


def sample_branch_pair(printed, pins, observations, query, rng, *, width_limit=None):
    model = BranchReference(NumberedCyclicSAT(printed), pins, observations, width_limit=width_limit)
    if model.fiber.logical_count * model.law.q > model.g:
        raise ValueError("this temperature lacks the certified two-trial bound")
    return model.draw_pair(query,rng)
