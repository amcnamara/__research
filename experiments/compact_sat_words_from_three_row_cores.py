"""Signed two-row ownership on a five-occurrence SAT source with three internal rows per core."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, product

import networkx as nx

from compact_sat_words_from_four_row_cores import forbidden, literal_loss
from odd_right_labels_for_conditioned_folded_sat_queries import local_word
from projected_clause_labels_on_the_compact_sat_source import ClauseLabelSource, complete_from_local_labels


@dataclass(frozen=True)
class Ports:
    sites: tuple
    legal: tuple
    row_ids: tuple
    signs: tuple
    active_masks: tuple
    safe_pairs: tuple
    cross_conflict: bool

    @classmethod
    def read(cls, sites, legal, row_ids, signs):
        masks = tuple(sum(int((x >> (j//2) & 1) == s) << j for j, s in enumerate(signs))
                      for x in legal)
        safe = []
        for a, b in combinations(range(3), 2):
            if all(any((mask >> i) & (mask >> j) & 1 for mask in masks)
                   for i in (2*a, 2*a+1) for j in (2*b, 2*b+1)):
                safe.append((a, b))
        if not safe:
            raise ValueError("three excluded corners cannot obstruct all three site pairs")
        return cls(tuple(sites), tuple(legal), tuple(row_ids), tuple(signs), masks,
                   tuple(safe), len(safe) < 3)

    def robust_slots(self):
        if len(self.safe_pairs) == 3:
            return ((0, 1, 2),)
        if len(self.safe_pairs) == 1:
            return (self.safe_pairs[0],)
        a, b = map(set, self.safe_pairs)
        return (tuple(a & b), tuple(sorted(a ^ b)))


@dataclass(frozen=True)
class Ownership:
    word: dict
    owners: dict
    loss: int
    distance: int


class ThreeRowSource:
    def __init__(self, rows):
        self.labels = ClauseLabelSource(rows)
        self.rows = self.labels.rows
        scopes = self.labels.weights
        cores = sorted(s for s, w in scopes.items() if w == 3)
        covered = sorted(v for core in cores for v in core)
        if covered != list(self.labels.sites) or any(w > 3 for w in scopes.values()):
            raise ValueError("expected disjoint triples of multiplicity three covering every site")
        self.outside = tuple(row for row in self.rows if scopes[tuple(sorted(map(abs, row)))] != 3)
        ports = defaultdict(list)
        for i, row in enumerate(self.outside):
            for v in row:
                ports[abs(v)].append((i, int(v > 0)))
        self.cores = []
        for s in cores:
            if any(len(ports[v]) != 2 for v in s):
                raise ValueError("expected two exterior occurrences at every core site")
            rows, signs = zip(*(entry for v in s for entry in ports[v]), strict=True)
            self.cores.append(Ports.read(s, self.labels.allowed[s], rows, signs))

    def _finish(self, owners):
        requested = [0] * len(self.cores)
        for c, j in owners.values():
            requested[c] |= 1 << j
        word = {}
        for c, req in zip(self.cores, requested, strict=True):
            chosen = next(x for x, mask in zip(c.legal, c.active_masks, strict=True) if mask & req == req)
            word.update((v, chosen >> j & 1) for j, v in enumerate(c.sites))
        labels = self.labels.nearest_labels(word)
        distance = sum(self.labels.weights[s]*(local_word(s, word) ^ y).bit_count() for s, y in labels.items())
        loss = literal_loss(self.rows, word)
        assert loss <= len(self.outside) - len(owners) and loss <= distance <= 2*loss
        return Ownership(word, owners, loss, distance)

    def _flow(self, fixed=None):
        graph = nx.DiGraph()
        start, end = ("start",), ("end",)
        for r in range(len(self.outside)):
            graph.add_edge(start, ("r", r), capacity=1)
        choices = {}
        for i, core in enumerate(self.cores):
            base = ("core", i)
            graph.add_edge(base, end, capacity=2)
            if fixed is None:
                for k, sites in enumerate(core.robust_slots()):
                    group = ("group", i, k)
                    graph.add_edge(group, base, capacity=2 if len(core.safe_pairs) != 2 else 1)
                    for s in sites:
                        site = ("site", i, s)
                        graph.add_edge(site, group, capacity=1)
                        for j in (2*s, 2*s+1):
                            r = core.row_ids[j]
                            graph.add_edge(("r", r), site, capacity=1)
                            choices[r, site] = i, j
                continue
            for j, r in enumerate(core.row_ids):
                if i in fixed:
                    if not (fixed[i] >> j & 1):
                        continue
                    destination = base
                else:
                    site = j//2
                    destination = ("site", i, site)
                    cap = 2 if core.signs[2*site] == core.signs[2*site+1] else 1
                    graph.add_edge(destination, base, capacity=cap)
                graph.add_edge(("r", r), destination, capacity=1)
                choices[r, destination] = i, j
        size, flow = nx.maximum_flow(graph, start, end, flow_func=nx.algorithms.flow.dinitz)
        owners = {r: choices[r, dest] for r in range(len(self.outside))
                  for dest, count in flow["r", r].items() if count == 1}
        assert len(owners) == size
        return self._finish(owners)

    def robust_word(self):
        """Find the largest flow using subsets of extendible signed site-pair bases."""
        return self._flow()

    def exact_owners(self):
        """Maximize the number of simultaneously owned rows, with two owners' slots per core."""
        best = self.robust_word()
        if len(best.owners) == len(self.outside):
            return best
        special = [i for i, c in enumerate(self.cores) if c.cross_conflict]
        options = []
        for i in special:
            masks = set(self.cores[i].active_masks)
            options.append(sorted(x for x in masks if not any(x != y and x & y == x for y in masks)))
        for selected in product(*options):
            candidate = self._flow(dict(zip(special, selected, strict=True)))
            if len(candidate.owners) > len(best.owners):
                best = candidate
            if len(best.owners) == len(self.outside):
                break
        return best

    def compact_word(self, printed, addresses, *, old=None, fresh_true_literals=()):
        if old is None:
            old = self.robust_word().word
        return complete_from_local_labels(printed, self.labels.nearest_labels(old), addresses,
                                          fresh_true_literals=fresh_true_literals)


def mode_rows(rare, other, last):
    return tuple(forbidden((rare, other, last), x) for x in (3, 5, 7))


def six_occurrence_split(rows, *, two_rare=False):
    """Literal gap lift using either one-versus-five or two-versus-four at every core."""
    source = ClauseLabelSource(rows)
    n = 3*len(source.rows)
    sites = [tuple(range(3*i+1, 3*i+4)) for i in range(3*n)]
    clone, guard, helper = sites[:n], sites[n:2*n], sites[2*n:]
    groups = defaultdict(list)
    spare = []
    printed = []
    for i, (orig, incoming, outgoing) in enumerate(clone):
        lit = source.rows[i//3][i%3]
        groups[abs(lit)].append(i)
        rare, majority = (incoming, outgoing) if lit < 0 else (outgoing, incoming)
        printed.extend(mode_rows(rare, orig, majority))
        spare.append(tuple(-v if not two_rare and v == rare else v for v in clone[i]))
        printed.extend(mode_rows(*guard[i]))
        printed.extend(mode_rows(*helper[i]))
        a, b, c = guard[i]
        t = helper[i][0]
        printed.append((b, c, t))
        printed.append((b, c, helper[i][1]) if two_rare else (-a, b, -t))
    for i in range(0, n, 3):
        printed.append(tuple(clone[j][0] for j in range(i, i+3)))
    for group in groups.values():
        for i, j in zip(group, group[1:]+group[:1], strict=True):
            printed.append((clone[i][2], clone[j][1], guard[i][0]))
    if two_rare:
        for i in range(n):
            printed.append((guard[i][0], helper[i][0], helper[(i+1) % n][2]))
        for i in range(0, n, 3):
            j, k = i+1, i+2
            printed.extend(((spare[i][0], spare[j][0], helper[k][1]),
                            (spare[j][1], spare[k][0], helper[i][1]),
                            (spare[k][1], spare[i][1], helper[j][1]),
                            (spare[i][2], spare[j][2], helper[k][2]),
                            (spare[k][2], helper[i][2], helper[j][2])))
    else:
        for i, (x, y, _) in enumerate(spare):
            printed.append((x, helper[i][1], helper[(i+1) % n][2]))
            printed.append((y, helper[(i+1) % n][1], helper[(i+2) % n][2]))
        for i in range(0, n, 3):
            printed.extend(((spare[i][2], spare[i+1][2], guard[i+2][2]),
                            (spare[i+2][2], guard[i][2], guard[i+1][2])))

    def lift(bits):
        if len(bits) != n or any(bit not in (0, 1) for bit in bits):
            raise ValueError("one Boolean clone bit per original occurrence is required")
        word = {}
        for i, bit in enumerate(bits):
            lit = source.rows[i//3][i%3]
            word.update(zip(clone[i], (bit ^ (lit < 0), bit, 1-bit), strict=True))
            word.update(zip(guard[i], (0, 1, 1), strict=True))
            word.update(zip(helper[i], (0, 1, 1), strict=True))
        return word

    return tuple(printed), lift
