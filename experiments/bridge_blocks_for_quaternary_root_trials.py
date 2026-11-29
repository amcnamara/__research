"""Certify the original fair tree trial on a cubic graph assembled across bridges."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product

from bond_port_support_on_closed_additions import PortSupport, SupportedRootLaw, combine, find_bond_tree, scalar_on_tree
from eliminating_closed_quaternary_components import QuotientElimination
from root_support_on_mixed_quaternary_additions import quotient
from sampling_closed_quaternary_additions import ClosedQuaternaryLaw, DIGITS, port_sign


def bridge_partition(adj, root):
    """Root the tree of bridge-free blocks by an iterative low-link search."""
    parent = {root:None}
    order = [root]
    first = {root:0}
    low = {root:0}
    stack = [(root,iter(adj[root].items()))]
    bridges = set()
    while stack:
        u, links = stack[-1]
        item = next(links,None)
        if item is None:
            stack.pop()
            if parent[u] is not None:
                v, edge = parent[u]
                if low[u] > first[v]:
                    bridges.add(edge)
                low[v] = min(low[v],low[u])
            continue
        v, edge = item
        if parent[u] == (v,edge):
            continue
        if v in first:
            low[u] = min(low[u],first[v])
        else:
            parent[v] = (u,edge)
            first[v] = low[v] = len(order)
            order.append(v)
            stack.append((v,iter(adj[v].items())))
    blocks, owner, children = {}, {}, defaultdict(list)
    for u in order:
        if u == root:
            owner[u] = root
            blocks[root] = ([],None)
        else:
            v, edge = parent[u]
            if edge in bridges:
                owner[u] = u
                blocks[u] = ([],edge)
                children[owner[v]].append((u,v))
            else:
                owner[u] = owner[v]
        blocks[owner[u]][0].append(u)
    return blocks,children


def raw_factors(law, root):
    """The output -1 reads the signed residual at the original root packet."""
    factors = {}
    for v, table in enumerate(law.tables):
        words = set()
        for digits in product(DIGITS,repeat=3):
            residue = sum(port_sign(i)*frame[z] for i,(frame,z) in enumerate(zip(table.frames,digits))) % 4
            if v == root:
                words.add(digits+(residue,))
            elif not residue:
                words.add(digits)
        ports = table.ports+((-1,) if v==root else ())
        factors[v] = PortSupport(ports,frozenset(words),F(1))
    return factors


def root_across_bridges(factors, blocks, children, root, limit):
    messages = {}
    width = 0
    for anchor, (vertices,parent_edge) in reversed(blocks.items()):
        outward = -1 if anchor==root else parent_edge
        local = {v:factors[v] for v in vertices if v!=anchor}
        local[anchor] = factors[anchor]
        for child, incident in children[anchor]:
            local[incident] = combine(local[incident],messages[child])
        # Root the bond tree at the packet carrying the one external output.
        shapes = {v:PortSupport(tuple(e for e in f.ports if e!=outward),frozenset(),F(0))
                  for v,f in local.items()}
        tree = find_bond_tree(shapes,limit)
        if tree is None:
            raise ValueError("a bridge-free block exceeds the requested carving width")
        value, used = scalar_on_tree(local,tree,external=(outward,))
        width = max(width,used)
        lower = value.minimum
        for child,_ in children[anchor]:
            other = messages[child]
            if len(other.words)>len(value.words):
                raise AssertionError("a connected two-port transfer lost support")
            if len(other.words)==len(value.words):
                lower = max(lower,other.minimum)
        messages[anchor] = PortSupport(value.ports,value.words,lower)
    return messages,width


class BridgeBlockRootLaw(SupportedRootLaw):
    def __init__(self, rows, *, names=None, width=4):
        self.law = ClosedQuaternaryLaw(rows,names=names)
        root = self.law.graph.order[0]
        factors = raw_factors(self.law,root)
        blocks,children = bridge_partition(self.law.graph.adj,root)
        self.messages, self.width = root_across_bridges(factors,blocks,children,root,width)
        self.residual = self.messages[root]
        self.lower = self.residual.minimum if (0,) in self.residual.words else F(0)


def separator_order(vertices, edges, width):
    """A logarithmic-depth elimination order if small balanced separators exist."""
    if type(width) is not int or width<0:
        raise ValueError("width must be a nonnegative integer")
    adjacent = {v:set() for v in vertices}
    for u,v in edges:
        adjacent[u].add(v)
        adjacent[v].add(u)

    def components(remaining):
        parts = []
        while remaining:
            part = [remaining.pop()]
            for v in part:
                found = adjacent[v] & remaining
                part.extend(found)
                remaining -= found
            parts.append(part)
        return parts

    def ordered(sites):
        if len(sites)<=width+1:
            return list(sites)
        for cut in combinations(sorted(sites),width+1):
            parts = components(sites-set(cut))
            if all(2*len(part)<=len(sites) for part in parts):
                return [v for part in parts for v in ordered(set(part))]+list(cut)
        raise ValueError("the requested balanced separator was absent")

    return ordered(set(vertices))


class ComponentTreewidthRootLaw(SupportedRootLaw):
    """Price the fair tree from the exact count on the aligned component graph."""

    def __init__(self, rows, *, names=None, width=3, order=None):
        self.law = ClosedQuaternaryLaw(rows,names=names)
        if order is None:
            charges,edges = quotient(self.law)
            order = separator_order(charges,edges,width)
        counter = QuotientElimination(self.law,order)
        self.width = counter.width
        self.lower = F(counter.count(),4**len(self.law.chords))
