"""Change a cold named preimage while keeping its observed buffer and every bundle parity."""

from collections import defaultdict
from dataclasses import dataclass

import networkx as nx

from canceling_unobserved_star_components_in_activity_polynomials import indices
from planar_ordinary_sat_reference_with_separated_pinned_components import BufferedBundleWords
from synthesizing_pauli_clause_updates import parity
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms


@dataclass
class RepairedWord:
    canonical: int
    loss: int
    physical: dict
    edits: int
    method: str
    omitted_free_stars: int


def align_pure_bundles(sample, masks, signs):
    """Keep each parity and leave all names outside the supplied bundles fixed."""
    out = sample
    for block in masks:
        sites = tuple(indices(block))
        mixed = [j for j in sites if len(signs[j]) > 1]
        if len(mixed) > 1:
            return None
        pure = sum(1 << j for j in sites if signs[j] == {1})
        if parity((sample ^ pure) & block):
            slack = (1 << mixed[0]) if mixed else ((sample ^ pure) & block)
            pure ^= slack & -slack
        out = (out & ~block) | pure
    return out


class NativeParityRepair:
    def __init__(self, native, addresses, center_count, *, flipped=0):
        self.native = native
        self.fiber = BufferedSitePrograms(native.restriction(addresses, flipped), len(native.sites), center_count)
        groups = BufferedBundleWords(self.fiber, 0, 1).bundles
        self.free = {i: block for i, block in enumerate(groups) if not block & self.fiber.pinned}
        if not self.free or any(block.bit_count() != 30 or (block & self.fiber.pinned) not in (0, block)
                                for block in groups):
            raise ValueError("expected whole fixed or free thirty-site groups")
        self.group = {site: i for i, block in enumerate(groups) for site in indices(block)}
        pos = {x: i for i, x in enumerate(native.sites)}
        data = defaultdict(list)
        self.signs = defaultdict(set)
        for p, a, b in native.checks.model.rows:
            i, j = pos[abs(a)], pos[abs(b)]
            data[abs(p)].append((i, j, 1 ^ (a < 0) ^ (b < 0)))
            self.signs[i].add(int(a < 0))
            self.signs[j].add(int(b < 0))
        self.pairs = []
        self.rosters = []
        for p in native.checks.pivots:
            rows = data[p]
            rosters = {tuple(sorted((self.group[i], self.group[j]))) for i, j, _ in rows}
            if len(rows) != 30 or len(rosters) != 1 or len({k for i,j,_ in rows for k in (i,j)}) != 60:
                raise ValueError("each star needs a full matching between the same two groups")
            ends = rosters.pop()
            if ends[0] == ends[1]:
                raise ValueError("each star needs two distinct groups")
            self.pairs.append(rows)
            self.rosters.append(ends)

    def canonical(self, word):
        return sum((1 ^ word[abs(self.native.mapping[v])] ^ int(self.native.mapping[v] < 0)) << j
                   for j, v in enumerate(self.native.sites))

    def _pure(self, sample):
        aligned = align_pure_bundles(sample, self.free.values(), self.signs)
        if aligned is None:
            return None
        return aligned & (self.fiber.pinned | sum(self.free.values()))

    def _opposed(self, sample):
        # A distance cut keeps a spanning tree, including on an odd circumference.
        graph = nx.Graph()
        graph.add_nodes_from(self.free)
        graph.add_edges_from((u,v) for u,v in self.rosters if u in self.free and v in self.free)
        levels = nx.single_source_shortest_path_length(graph, min(self.free))
        if len(levels) != len(self.free):
            raise ValueError("the requested free group graph must be connected")
        adjacency = defaultdict(list)
        omitted = 0
        for (u,v), rows in zip(self.rosters, self.pairs, strict=True):
            if u not in self.free or v not in self.free:
                continue
            if (levels[u] - levels[v]) % 2 == 0:
                omitted += 1
                continue
            for i,j,delta in rows:
                adjacency[i].append((j,delta))
                adjacency[j].append((i,delta))
        base = {}
        sections = []
        inconsistent = []
        for root in sorted(adjacency):
            if root in base:
                continue
            todo = [root]
            base[root] = 0
            sites = []
            conflict = False
            while todo:
                i = todo.pop()
                sites.append(i)
                for j, delta in adjacency[i]:
                    value = base[i] ^ delta
                    if j in base:
                        conflict |= base[j] != value
                    else:
                        base[j] = value
                        todo.append(j)
            if len(sites) != len(self.free) or {self.group[i] for i in sites} != self.free.keys():
                raise ValueError("a connected pair component must contain one site from each free group")
            if conflict:
                inconsistent.append(len(sections))
            sections.append((sum(1 << i for i in sites), sum(base[i] << i for i in sites)))
        if len(sections) != 30 or len(inconsistent) > 1:
            raise ValueError("more than one slack component is needed or a group is incomplete")
        best = None
        for slack in inconsistent or range(len(sections)):
            out = sample & self.fiber.pinned
            alternatives = []
            for j, (mask, zero) in enumerate(sections):
                if j == slack:
                    continue
                d0 = ((sample ^ zero) & mask).bit_count()
                d1 = mask.bit_count() - d0
                out |= zero ^ (mask if d1 < d0 else 0)
                alternatives.append((abs(d1-d0), j, mask))
            slack_mask = sections[slack][0]
            for block in self.free.values():
                if parity((sample ^ out) & block):
                    out |= block & slack_mask
            # Flipping one whole opposed component flips all slack bits. For each phase
            # the cheapest correction is either none or the cheapest single component.
            changed_phase = out ^ min(alternatives)[2] ^ slack_mask
            for word in (out, changed_phase):
                candidate = ((sample ^ word).bit_count(), word)
                if best is None or candidate < best:
                    best = candidate
        return best[1], omitted

    def repair(self, sampled_physical, *, use_pure=True):
        sample = self.canonical(sampled_physical)
        word = self._pure(sample) if use_pure else None
        method, omitted = "pure", 0
        if word is None:
            word, omitted = self._opposed(sample)
            method = "opposed"
        diff = sample ^ word
        if diff & self.fiber.pinned or any(parity(diff & block) for block in self.free.values()):
            raise ArithmeticError("a pinned site or group parity changed")
        loss, physical = self.native.complete(word)
        return RepairedWord(word, loss, physical, diff.bit_count(), method, omitted)
