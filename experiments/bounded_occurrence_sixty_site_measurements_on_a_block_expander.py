"""Recover named exterior words from bounded-degree length-60 observations on 61-site blocks."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt

import networkx as nx

from decoding_exterior_differences_from_three_shared_sites import rational_power_words, sufficient_power_rounds
from sampler_local_views import mgg_edges
from synthesizing_pauli_clause_updates import parity


class BlockMeasurements:
    def __init__(self, names):
        self.side = isqrt(names//122)
        if self.side < 1:
            raise ValueError("the block layout needs at least 122 exterior sites")
        half = self.side**2
        self.blocks = 2*half
        self.covered = 61*self.blocks
        # Retain edge multiplicities. Every loop on the base becomes two ordinary cross edges.
        self.links = []
        base_degree = Counter()
        for u,v in mgg_edges(self.side):
            self.links.extend(((u,half+v),(v,half+u)))
            base_degree.update((u,v))
        for u in range(half):
            self.links.extend([(u,half+u)]*(9-base_degree[u]))
        degree = Counter(i for edge in self.links for i in edge)
        if set(degree.values()) != {9} or len(degree)!=self.blocks:
            raise ArithmeticError("the labeled double must be nine-regular")
        self.local = (1<<61)-1
        self.first = (1<<29)-1
        self.second = (1<<31)-1
        self.scopes = [(self.local^(1<<j)) << (61*i) for i in range(self.blocks) for j in range(61)]
        self.scopes.extend((self.first << (61*u)) | (self.second << (61*v)) for u,v in self.links)

    def candidates(self, measurements):
        if len(measurements)!=len(self.scopes) or any(bit not in (0,1) for bit in measurements):
            raise ValueError("supply one measured label per sixty-site scope")
        relative = sum(bit<<j for j,bit in enumerate(measurements[:self.covered]))
        signs = []
        for (u,v),bit in zip(self.links,measurements[self.covered:],strict=True):
            mask = (self.first << (61*u)) | (self.second << (61*v))
            signs.append(bit ^ parity(relative & mask))
        graph = nx.Graph()
        graph.add_edges_from(self.links)
        first_sign = dict(zip(self.links,signs))
        tree = {0:0}
        for u,v in nx.bfs_edges(graph,0):
            edge = (u,v) if u<v else (v,u)
            tree[v] = tree[u] ^ first_sign[edge]
        votes = defaultdict(lambda:[0,0])
        for (u,v),sign in zip(self.links,signs,strict=True):
            votes[u,v][sign ^ tree[u] ^ tree[v]] += 1

        def exterior(orientation):
            value = relative
            for i,bit in enumerate(orientation):
                if bit ^ tree[i]:
                    value ^= self.local << (61*i)
            return value

        yield exterior([0]*self.blocks)
        if all(one==0 for _,one in votes.values()):
            return
        rounds = sufficient_power_rounds(self.blocks,Fraction(1,self.blocks**2))
        for answer in rational_power_words(list(range(self.blocks)),votes,rounds):
            yield exterior([answer[i] for i in range(self.blocks)])
