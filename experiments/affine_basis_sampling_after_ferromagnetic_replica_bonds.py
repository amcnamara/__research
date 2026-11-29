"""Sample a signed external parity program using zero-field replica bonds and a preselected row basis."""

from dataclasses import dataclass
from fractions import Fraction as F

import networkx as nx
from networkx.utils import UnionFind

from rounding_noisy_conditionals_on_cold_sat_row_bases import coin_draw
from synthesizing_pauli_clause_updates import binary_system, parity


@dataclass(frozen=True)
class SoftRow:
    scope: frozenset
    target: int
    copies: int


def parity_mask(scope, owners):
    mask = 0
    for v in scope:
        mask ^= 1 << owners[v]
    return mask


def independent_rows(rows,owners):
    """A greedy maximum-strength independent subset of the signed physical scopes on whole clusters."""
    pivots = {}
    basis = []
    for i in sorted(range(len(rows)),key=lambda j:-rows[j].copies):
        word = parity_mask(rows[i].scope,owners)
        while word:
            pivot = word.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = word
                basis.append(i)
                break
            word ^= pivots[pivot]
    return basis


class ReplicaBonds:
    def __init__(self,sites,edges,weight):
        self.nodes = tuple(sorted(sites))
        self.weight = F(weight)
        self.penalty = 2*self.weight/(1+self.weight**2)
        self.edges = tuple(edges)
        self.graph = nx.Graph()
        self.graph.add_nodes_from(self.nodes)
        for u,v,sign in self.edges:
            if self.graph.has_edge(u,v):
                old = self.graph[u][v]
                if old["sign"]!=sign:
                    raise ValueError("parallel equality rows must have consistent signs")
                old["copies"] += 1
            else:
                self.graph.add_edge(u,v,sign=sign,copies=1)
        self.phase = {}
        self.owner = {}
        for j,group in enumerate(nx.connected_components(self.graph)):
            root = min(group)
            self.phase[root] = 0
            for u,v in nx.bfs_edges(self.graph,root):
                self.phase[v] = self.phase[u]^self.graph[u][v]["sign"]
            self.owner.update((v,j) for v in group)
        if any(self.phase[u]^self.phase[v]!=s for u,v,s in self.edges):
            raise ValueError("the signed equality program requires a consistent physical gauge")

    def forest_bonds(self,rng):
        """Exact FK connected components on trees of parallel bundles."""
        if not nx.is_forest(self.graph):
            raise ValueError("the analytic bond draw here requires a forest after combining parallel edges")
        chosen = []
        for u,v,data in self.graph.edges(data=True):
            cost = self.penalty**data["copies"]
            if coin_draw((1-cost)/(1+cost),rng):
                chosen.append((u,v))
        return chosen

    def groups(self,bonds):
        union = UnionFind(self.nodes)
        for u,v in bonds:
            union.union(u,v)
        group = {}
        return {v:group.setdefault(union[v],len(group)) for v in self.nodes}

    def program(self,rows):
        return RootProgram(self,rows)


class RootProgram:
    def __init__(self,chart,rows):
        self.chart = chart
        self.rows = tuple(rows)
        self.basis = independent_rows(self.rows,chart.owner)
        self.extra = sorted(set(range(len(self.rows)))-set(self.basis))
        self.missing_strength = sum(self.rows[j].copies for j in self.extra)
        self.offset = [sum(chart.phase[v] for v in row.scope)%2 for row in self.rows]

    def attempt(self,bonds,rng):
        ids = self.chart.groups(bonds)
        masks = [parity_mask(row.scope,ids) for row in self.rows]
        rhs = []
        for j in self.basis:
            row = self.rows[j]
            miss = self.chart.weight**row.copies
            target = row.target ^ self.offset[j] ^ coin_draw(miss/(1+miss),rng)
            rhs.append((masks[j],target))
        root,free = binary_system(rhs,len(set(ids.values())))
        if root is None:
            raise ArithmeticError("contracting the actual bond components destroyed a logical basis")
        for direction in free:
            if rng.randrange(2):
                root ^= direction
        cost = sum(self.rows[j].copies for j in self.extra
                   if parity(root&masks[j])^self.offset[j]^self.rows[j].target)
        if not coin_draw(self.chart.weight**cost,rng):
            return None
        return {v:((root>>group)&1)^self.chart.phase[v] for v,group in ids.items()}

    def sample(self,bond_draw,rng,cap):
        for trial in range(1,cap+1):
            sample = self.attempt(bond_draw(rng),rng)
            if sample is not None:
                return sample,trial
        return None,cap
