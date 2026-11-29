"""Exact counts and named unranking by the repeated labels crossing edges of a packet tree."""

from collections import Counter
from itertools import product
from math import prod
from random import SystemRandom

from recovering_quaternary_addition_from_signed_packets import DIGITS
from sampling_closed_quaternary_additions import AdditiveForestCounts, named_digit_word
from sampling_quaternary_additions_with_repeated_registers import RegisteredQuaternarySource


class _Node:
    def __init__(self, table, cut, parent_edge, children, high):
        self.table = table
        self.cut = cut
        self.parent_slot = None if parent_edge is None else table.ports.index(parent_edge)
        self.children = tuple((child,table.ports.index(edge)) for child,edge in children)
        self.high_slots = [(e,j) for j,e in enumerate(table.ports) if e in high]
        self.bag = tuple(sorted(set(cut).union(
            (e for e,_ in self.high_slots), *(child.cut for child,_ in self.children)
        )))
        self.triples = tuple((x,y,table.outputs[4*x+y]) for x,y in product(DIGITS,repeat=2))
        self.counts = Counter()
        for key, _, _, _, weight in self.choices():
            self.counts[key] += weight

    def choices(self, fixed=None):
        pinned = {} if fixed is None else dict(zip(self.cut, fixed[0]))
        domains = [(pinned[e],) if e in pinned else DIGITS for e in self.bag]
        for labels in product(*domains):
            assigned = dict(zip(self.bag,labels))
            boundary = tuple(assigned[e] for e in self.cut)
            child_labels = [tuple(assigned[e] for e in child.cut) for child,_ in self.children]
            for digits in self.triples:
                if any(assigned[e] != digits[j] for e,j in self.high_slots):
                    continue
                out = None if self.parent_slot is None else digits[self.parent_slot]
                if fixed is not None and out != fixed[1]:
                    continue
                keys = [(label,digits[j]) for label,(_,j) in zip(child_labels,self.children)]
                weight = prod(child.counts[key] for key,(child,_) in zip(keys,self.children))
                if weight:
                    yield (boundary,out), assigned, digits, keys, weight


class _CountedSource(RegisteredQuaternarySource):
    def witness(self, *, excluded=()):
        known = set(excluded)
        for i in range(min(self.count,len(known)+1)):
            word = self.unrank(i)
            if word not in known:
                return word
        return None

    def draw(self, rng=None):
        if not self.count:
            raise ValueError("the printed tree has no named solution")
        rng = SystemRandom() if rng is None else rng
        return self.unrank(rng.randrange(self.count))

    def physical_sampler(self, retained, *, tolerance=None):
        from completing_balanced_physical_witnesses import balanced_full_sampler
        if not self.count:
            raise ValueError("balanced completion requires a feasible formula")
        return balanced_full_sampler(self.names,self.rows,retained,self.draw,tolerance=tolerance)


def tree_boundaries(source):
    """Recognize one closed residual tree and compute all repeated-label cuts without tabulation."""
    n = len(source.tables)
    if any(len(ports) < 2 for ports in source.uses):
        raise ValueError("a free dangling register leaves an open residual")
    adjacent = [[] for _ in source.tables]
    links = 0
    for e, ports in enumerate(source.uses):
        if len(ports) == 2:
            (v,_),(w,_) = ports
            adjacent[v].append((w,e))
            adjacent[w].append((v,e))
            links += 1
    order = [0]
    parent = {0: (None,None)}
    for v in order:
        for w,e in adjacent[v]:
            if w not in parent:
                order.append(w)
                parent[w] = v,e
    if len(order) != n or links != n-1:
        raise ValueError("the free two-occurrence registers must form a single packet tree")

    high = set(source.repeated)
    pending = [Counter(e for e in t.ports if e in high) for t in source.tables]
    cuts = {}
    for v in reversed(order):
        p, edge = parent[v]
        cut = tuple(sorted(e for e,t in pending[v].items() if t < len(source.uses[e])))
        if p is not None:
            pending[p].update({e: pending[v][e] for e in cut})
        cuts[v] = cut
    return adjacent, order, parent, cuts


class SharedLabelTreeLaw(_CountedSource):
    """The closed residual must be one tree. The cut label width is computed from the print."""

    def __init__(self, rows, *, names=None):
        super().__init__(rows,names=names)
        adjacent, order, parent, cuts = tree_boundaries(self)
        high = set(self.repeated)
        nodes = {}
        for v in reversed(order):
            p, edge = parent[v]
            children = [(nodes[w],e) for w,e in adjacent[v] if w != p]
            nodes[v] = _Node(self.tables[v],cuts[v],edge,children,high)
        self.root = nodes[0]
        self.width = max(len(node.cut) for node in nodes.values())
        self.bag_width = max(len(node.bag) for node in nodes.values())
        self.count = self.root.counts[(), None] << len(self.padding)

    def unrank(self, rank):
        if type(rank) is not int or not 0 <= rank < self.count:
            raise ValueError("rank outside the full named witness fiber")
        rank,padding = divmod(rank,1 << len(self.padding))
        stack = [(self.root,((),None),rank)]
        values = {}
        while stack:
            node,key,index = stack.pop()
            for _, high, digits, keys, weight in node.choices(key):
                if index >= weight:
                    index -= weight
                    continue
                values.update(high)
                values.update(zip(node.table.ports,digits))
                for (child,_), child_key in zip(node.children,keys):
                    index,child_index = divmod(index,child.counts[child_key])
                    stack.append((child,child_key,child_index))
                break
            else:
                raise AssertionError("a positive table rank lost its term")
        return named_digit_word(self.registers,self.tables,self.padding,values,padding)


class AlignedForestSource(_CountedSource, AdditiveForestCounts):
    """Recover independent residue tables before choosing a method for counting them."""

    def __init__(self, rows, *, names=None):
        super().__init__(rows,names=names)
        adjacent = [[] for _ in self.tables]
        for edge, ports in enumerate(self.uses):
            if len(ports) != 2:
                continue
            (u,left),(v,right) = ports
            for slope in (1,-1):
                if all((right[x]-right[0]-slope*(left[x]-left[0])) % 4 == 0 for x in DIGITS):
                    adjacent[u].append((v,edge,slope))
                    adjacent[v].append((u,edge,slope))
                    break
        self.roots, self.order, self.pivot = [], [], {}
        owner, sign = {}, {}
        for root in range(len(self.tables)):
            if root in owner:
                continue
            group = len(self.roots)
            self.roots.append(root)
            owner[root], sign[root] = group, 1
            sites = [root]
            for u in sites:
                for v,edge,slope in adjacent[u]:
                    if v not in owner:
                        owner[v], sign[v] = group, -sign[u]*slope
                        self.pivot[v] = edge
                        sites.append(v)
            self.order.extend(sites)
        self.free = sorted(set(range(len(self.uses)))-set(self.pivot.values()))
        constants = [0]*len(self.roots)
        for edge in self.pivot.values():
            for v,frame in self.uses[edge]:
                constants[owner[v]] += sign[v]*frame[0]
        self.target = tuple(-z % 4 for z in constants)
        self.contributions = []
        for edge in self.free:
            vectors = []
            for x in DIGITS:
                delta = [0]*len(self.roots)
                for v,frame in self.uses[edge]:
                    delta[owner[v]] += sign[v]*frame[x]
                vectors.append(tuple(z%4 for z in delta))
            self.contributions.append(vectors)
        self.suffix_counts = None


class AlignedForestLaw(AlignedForestSource):
    """Exact counts in four to the number of components of the aligned degree-two edges."""

    def __init__(self, rows, *, names=None):
        super().__init__(rows,names=names)
        self.count = self.forest_count() << len(self.padding)

    def unrank(self, rank):
        if type(rank) is not int or not 0 <= rank < self.count:
            raise ValueError("rank outside the full named witness fiber")
        rank,padding = divmod(rank,1 << len(self.padding))
        return named_digit_word(self.registers,self.tables,self.padding,self.forest_unrank(rank),padding)
