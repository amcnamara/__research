"""Uniform physical lifts and observable XORs for disjoint signed exterior measurements."""
from functools import reduce
from itertools import chain
from operator import xor

import networkx as nx

from named_parities_on_observed_planar_sat_fibers import impose


def parity(values):
    return reduce(xor, values, 0)


class PairedBundles:
    """Each bundle specifies (received free names, XOR offset for its logical spin)."""

    def __init__(self, bundles, observations):
        bundles = tuple((tuple(sites), rhs) for sites, rhs in bundles)
        if any(not sites or rhs not in (0, 1) for sites, rhs in bundles):
            raise ValueError("expected nonempty bundles with binary spin offsets")
        self.bundles = bundles
        self.owner = {name: i for i, (sites, _) in enumerate(bundles) for name in sites}
        if len(self.owner) != sum(len(sites) for sites, _ in bundles):
            raise ValueError("bundles overlap")
        self.root = len(bundles)
        graph = nx.MultiGraph()
        graph.add_nodes_from(range(self.root + 1))
        self.term = {}
        self.offset = {}
        self.columns = 0
        for names, rhs in observations:
            if len(names) not in (1, 2) or len(set(names)) != len(names) or rhs not in (0, 1):
                raise ValueError("expected a signed singleton or a pair of distinct names")
            if any(v not in self.owner or v in self.term for v in names):
                raise ValueError("measurements must use disjoint free names")
            if len(names) == 1:
                self.term[names[0]], self.offset[names[0]] = 0, rhs
            else:
                a, b = names
                self.term[a] = self.term[b] = 1 << self.columns
                self.offset[a], self.offset[b] = 0, rhs
                self.columns += 1
                graph.add_edge(self.owner[a], self.owner[b])
        for a in self.owner:
            if a not in self.term:
                self.term[a] = 1 << self.columns
                self.offset[a] = 0
                self.columns += 1
                graph.add_edge(self.owner[a], self.root)
        self.graph = graph
        self.rows = tuple(parity(self.term[a] for a in sites) for sites, _ in bundles)
        self.shifts = tuple(rhs ^ parity(self.offset[a] for a in sites) for sites, rhs in bundles)
        self.checks = tuple(sorted((sum(1 << i for i in part), parity(self.shifts[i] for i in part))
                                   for part in nx.connected_components(graph) if self.root not in part))
        self.dimension = self.columns - len(bundles) + len(self.checks)

    def cut_tree_probes(self):
        """At most one probe per bundle suffices to price any supplied spin support."""
        network = nx.Graph()
        network.add_nodes_from(self.graph)
        for a, b in self.graph.edges():
            if a != b:
                capacity = network.get_edge_data(a, b, default={}).get("capacity", 0)
                network.add_edge(a, b, capacity=capacity + 1)
        representatives = {col: name for name, col in self.term.items() if col}
        probes = []
        for component in nx.connected_components(network):
            if len(component) == 1:
                continue
            tree = nx.gomory_hu_tree(network.subgraph(component))
            root = self.root if self.root in component else min(component)
            order = list(nx.bfs_edges(tree, root))
            subtrees = {v: (0 if v == self.root else 1 << v) for v in component}
            for parent, child in reversed(order):
                mask = subtrees[child]
                subtrees[parent] |= mask
                rows = [i for i in component if i != self.root and (mask >> i) & 1]
                cut = parity(self.rows[i] for i in rows)
                names = []
                while cut:
                    col = cut & -cut
                    names.append(representatives[col])
                    cut ^= col
                assert len(names) == tree[parent][child]["weight"]
                sign = parity(self.shifts[i] for i in rows) ^ parity(self.offset[v] for v in names)
                probes.append((tuple(names), mask, sign))
        return tuple(sorted(probes, key=lambda item: len(item[0])))

    def section(self, spins, readings=()):
        """Solve for a spin and any additional observed raw bit values."""
        if spins < 0 or spins.bit_length() > len(self.bundles):
            raise ValueError("logical word has an out-of-range bit")
        logical = ((row, ((spins >> i) & 1) ^ self.shifts[i]) for i, row in enumerate(self.rows))
        measured = []
        for name, value in readings:
            if name not in self.term or value not in (0, 1):
                raise ValueError("invalid physical reading")
            measured.append((self.term[name], value ^ self.offset[name]))
        pivots = {}
        for row, rhs in chain(logical, measured):
            while row:
                pivot = row.bit_length()-1
                if pivot not in pivots:
                    pivots[pivot] = row, rhs
                    break
                other, value = pivots[pivot]
                row, rhs = row ^ other, rhs ^ value
            else:
                if rhs:
                    return None
        return tuple((p, *pivots[p]) for p in sorted(pivots))

    def lift(self, section, rng):
        """Choose a uniform named word from a nonempty logical section."""
        z = impose(rng.getrandbits(self.columns), section)
        return {v: (z & col).bit_count() % 2 ^ self.offset[v] for v, col in self.term.items()}

    def character(self, section, names):
        """Conditional XOR value, or None for an exactly unbiased XOR."""
        col, value = parity(self.term[v] for v in names), parity(self.offset[v] for v in names)
        for p, row, rhs in reversed(section):
            if (col >> p) & 1:
                col, value = col ^ row, value ^ rhs
        return None if col else value


def two_crossings(law, observations):
    """Rewire each 30-fold parallel bundle pair using exactly the same physical names."""
    groups = {}
    for (a,b), rhs in observations:
        i,j = law.owner[a], law.owner[b]
        if i == j:
            raise ValueError("expected a crossing")
        if i > j:
            i,j,a,b = j,i,b,a
        groups.setdefault((i,j), []).append((a,b,rhs))
    output, probes = [], {}
    for (i,j), group in sorted(groups.items()):
        left = sorted(a for a,_,_ in group)
        right = sorted(b for _,b,_ in group)
        if len(left) != 30 or set(left)!=set(law.bundles[i][0]) or set(right)!=set(law.bundles[j][0]):
            raise ValueError("a component must be one complete pair of 30-site bundles")
        output.extend([((left[0], right[0]), parity(v for _,_,v in group)), ((left[1], right[1]), 0)])
        for idx, sites in ((i,left),(j,right)):
            output.extend(((a,b),0) for a,b in zip(sites[2::2],sites[3::2],strict=True))
            probes[idx] = tuple(sites[:2])
    return tuple(output), probes
