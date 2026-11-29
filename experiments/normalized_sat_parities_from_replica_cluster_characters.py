"""Evaluate a signed addressed parity with few logical row dependencies and tractable cluster moments."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, prod

import networkx as nx

from synthesizing_pauli_clause_updates import binary_system


class TreeCluster:
    def __init__(self, sites, edges, penalty):
        graph = nx.Graph()
        graph.add_nodes_from(sites)
        for u,v,sign in edges:
            graph.add_edge(u,v,sign=sign)
        if not nx.is_tree(graph):
            raise ValueError("the equality component must be a tree")
        self.sites = frozenset(graph)
        self.edges = [(u,v,graph[u][v]["sign"]) for u,v in nx.bfs_edges(graph,min(graph))]
        self.plus = penalty.denominator+penalty.numerator
        self.minus = penalty.denominator-penalty.numerator
        self.total = self.plus**len(self.edges)

    def moment(self, marked):
        active = set(marked)
        links = 0
        sign = 1
        for u,v,toggle in reversed(self.edges):
            if v in active:
                active.remove(v)
                active.symmetric_difference_update((u,))
                links += 1
                if toggle:
                    sign = -sign
        return 0 if active else sign * self.minus**links * self.plus**(len(self.edges)-links)


@cache
def bipartite_numerator(degree, left_marks, right_marks, penalty):
    a,b = penalty.numerator,penalty.denominator
    total = 0
    for right in range(degree+1):
        signed_count = sum((-1)**j * comb(right_marks,j)*comb(degree-right_marks,right-j)
                           for j in range(max(0,right-degree+right_marks),min(right,right_marks)+1))
        zero = a**right * b**(degree-right)
        one = a**(degree-right) * b**right
        total += signed_count * (zero-one)**left_marks * (zero+one)**(degree-left_marks)
    return total


class BipartiteCluster:
    def __init__(self, left, right, flips, penalty):
        self.left, self.right = frozenset(left),frozenset(right)
        if len(self.left)!=len(self.right) or self.left & self.right:
            raise ValueError("the two complete bipartite shores must be disjoint and equally large")
        self.sites = self.left | self.right
        self.flips = frozenset(flips)
        self.penalty = penalty
        self.total = bipartite_numerator(len(self.left),0,0,penalty)

    def moment(self, marked):
        a,b = len(marked & self.left),len(marked & self.right)
        if (a+b)%2:
            return 0
        return (-1)**(len(marked & self.flips)%2)*bipartite_numerator(len(self.left),a,b,self.penalty)


class ReplicaReader:
    def __init__(self, clusters):
        self.clusters = tuple(clusters)
        self.owner = {v:i for i,c in enumerate(self.clusters) for v in c.sites}
        if len(self.owner)!=sum(len(c.sites) for c in self.clusters):
            raise ValueError("independent equality clusters must have disjoint named sites")

    def _logical_constraints(self, scopes, marks):
        constraints = [0]*len(self.clusters)
        for j,scope in enumerate(scopes):
            for v in scope:
                constraints[self.owner[v]] ^= 1 << j
        target = Counter(self.owner[v] for v in marks)
        return [(mask,target[i]%2) for i,mask in enumerate(constraints)]

    def character_sum(self, factors, marks):
        """The omitted positive scale is the same for all terminal sets in a program."""
        scopes = [frozenset(scope) for scope,_,_ in factors]
        solution,basis = binary_system(self._logical_constraints(scopes,marks),len(scopes))
        if solution is None:
            return 0
        terms = [solution]
        for row in basis:
            terms += [word ^ row for word in terms]
        coefficients = [(weight.denominator+weight.numerator,
                         (-1)**target*(weight.denominator-weight.numerator))
                        for _,target,weight in factors]
        total = 0
        for word in terms:
            visible = set(marks)
            coefficient = 1
            for j,scope in enumerate(scopes):
                take = (word>>j)&1
                coefficient *= coefficients[j][take]
                if take:
                    visible.symmetric_difference_update(scope)
            # Repeated local moments on equal clusters are frequent on the native examples.
            marks_by_cluster = [set() for _ in self.clusters]
            for v in visible:
                marks_by_cluster[self.owner[v]].add(v)
            values = Counter(c.moment(m) if m else c.total
                             for c,m in zip(self.clusters,marks_by_cluster,strict=True))
            total += coefficient * prod(value**copies for value,copies in values.items())
        return total

    def read(self, factors, scope, *, bits=None):
        partition = self.character_sum(factors,())
        signed = self.character_sum(factors,scope)
        if partition<=0 or abs(signed)>partition:
            raise ArithmeticError("the signed base moments did not give a positive normalized law")
        numerator,denominator = partition-signed,2*partition
        if bits is None:
            return Fraction(numerator,denominator)
        return Fraction((numerator << bits)//denominator,1 << bits)
