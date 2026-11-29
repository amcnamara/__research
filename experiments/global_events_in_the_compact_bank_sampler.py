"""Elementary coordinate events for deleting sparse obstructions in whole signed pivot samples."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

import networkx as nx

from separated_banks_at_balanced_stars import BankPlacement


@dataclass(frozen=True)
class EqualityEvent:
    kind: str
    pivots: tuple
    groups: tuple
    weight: Fraction = Fraction(1)

    def probability(self, pins):
        denominator = 1
        for size, variables, required in self.groups:
            known = {pins[v] for v in variables if v in pins}
            if required is not None:
                known.add(required)
            if len(known) > 1:
                return Fraction(0)
            free = sum(v not in pins for v in variables)
            denominator *= size**(free-int(not known))
        return Fraction(1, denominator)


def equality_event(kind, pivots, sizes, equal=(), pinned=(), weight=1):
    components = nx.utils.UnionFind()
    for u, v in equal:
        if sizes[u] != sizes[v]:
            raise ValueError("equality coordinates have different alphabets")
        components.union(u, v)
    fixed = {}
    for v, value in pinned:
        label = components[v]
        if not 0 <= value < sizes[v] or (label in fixed and fixed[label] != value):
            return None
        fixed[label] = value
    groups = []
    for group in components.to_sets():
        variables = tuple(sorted(group))
        first = variables[0]
        groups.append((sizes[first], variables, fixed.get(components[first])))
    return EqualityEvent(kind, tuple(sorted(set(pivots))), tuple(sorted(groups)), Fraction(weight))


class BankTrials:
    """Each candidate has independent bank and two internal coordinates in every row."""
    def __init__(self, model, banks, copies, count):
        if count < 1:
            raise ValueError("at least one candidate per old pivot is required")
        self.model, self.banks, self.copies, self.count = model,banks,copies,count
        self.layout = BankPlacement(model, banks, copies)
        self.sizes, self.coordinates = [], {}
        self.positions, self.bank_positions = {}, {}
        self.at_site = defaultdict(list)
        for p, rows in self.layout.stars.items():
            for i in range(count):
                node = (p,i)
                coords, contacts, destinations = [], {}, {}
                for c, _, a, b in rows:
                    v = len(self.sizes)
                    self.sizes.extend((banks, copies, copies))
                    coords.append((v,v+1,v+2))
                    destinations[c] = v
                    for lit, inside in ((a,v+1),(b,v+2)):
                        contacts[abs(lit)] = v, inside
                        self.at_site[abs(lit)].append(node)
                self.coordinates[node] = tuple(coords)
                self.positions[node], self.bank_positions[node] = contacts, destinations

    def site_equal(self, first, second, site):
        return tuple(zip(self.positions[first][site], self.positions[second][site], strict=True))

    def overload_events(self, degree_cap):
        for v, nodes in self.at_site.items():
            for a, b in combinations(nodes, 2):
                yield equality_event("degree charge", (a,b), self.sizes,
                                     self.site_equal(a,b,v), weight=Fraction(2,degree_cap))

    def square_events(self):
        possible = defaultdict(list)
        for node, sites in self.bank_positions.items():
            for c,d in combinations(sorted(sites), 2):
                for other in possible[c,d]:
                    equal = [(sites[x], self.bank_positions[other][x]) for x in (c,d)]
                    yield equality_event("repeated pair", (node,other), self.sizes, equal)
                possible[c,d].append(node)

    def cycle_events(self, half_girth):
        """Enumerate distinct candidate nodes and distinct successive site slots at each candidate."""
        if half_girth < 2:
            return
        for start, contacts in self.positions.items():
            for first in contacts:
                stack = [((start,), first, ())]
                while stack:
                    path, exit_site, equalities = stack.pop()
                    for nxt in self.at_site[exit_site]:
                        # Start at the least candidate. Both possible directions are harmless.
                        if nxt <= start or nxt in path:
                            continue
                        newpath = path+(nxt,)
                        constraints = equalities+self.site_equal(path[-1],nxt,exit_site)
                        for v in self.positions[nxt]:
                            if v == exit_site:
                                continue
                            if v != first and v in contacts:
                                closing = constraints+self.site_equal(nxt,start,v)
                                yield equality_event("ordinary cycle",newpath,self.sizes,closing)
                            if len(newpath) < half_girth:
                                stack.append((newpath,v,constraints))

    def connected_bank_sets(self, maximum):
        neighbors = {c: {d for p in self.model.interaction[c] for d in self.model.interaction[p] if d != c}
                     for c in self.model.sites}
        current = {frozenset(((c,a),)) for c in neighbors for a in range(self.banks)}
        for size in range(1,maximum+1):
            yield from sorted(current, key=lambda w: tuple(sorted(w)))
            if size == maximum:
                return
            following = set()
            for w in current:
                nearby = {d for c,_ in w for d in neighbors[c]}
                for d in nearby:
                    for a in range(self.banks):
                        if (d,a) not in w:
                            following.add(w | {(d,a)})
            current = following

    def dense_events(self, maximum, contact_budget):
        """Each pivot contributes a matching of disjoint slot pairs to a counted witness."""
        for w in self.connected_bank_sets(maximum):
            if len(w) < 2:
                continue
            choices = []
            for (c,a),(d,b) in combinations(sorted(w), 2):
                if c == d:
                    continue
                for p in self.model.interaction[c].keys() & self.model.interaction[d].keys():
                    for i in range(self.count):
                        node = p,i
                        slots = self.bank_positions[node]
                        choices.append((node,(slots[c],a),(slots[d],b)))
            needed = int(Fraction(contact_budget)*len(w)/3)+1
            for selected in combinations(choices, needed):
                requirements = [item for _,left,right in selected for item in (left,right)]
                if len({v for v,_ in requirements}) != 2*needed:
                    continue
                yield equality_event("dense contacts", (node for node,_,_ in selected), self.sizes,
                                     pinned=requirements)

    def sampled_tuple(self, node, pins):
        return tuple(tuple(pins[v] for v in coords) for coords in self.coordinates[node])

    def surviving_layout(self, pins, removed):
        result = BankPlacement(self.model, self.banks, self.copies)
        for node in self.coordinates:
            if node not in removed:
                result.add(result.entries(node[0], self.sampled_tuple(node,pins)))
        return result
