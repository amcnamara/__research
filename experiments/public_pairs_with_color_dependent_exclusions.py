"""A rainbow matching with two isolated sites per color and bounded other losses.

The public procedure receives signed triples only. It inherits the marker
and site unranking from the paired source. Each hit can now forbid several
destinations in its partner row, with a different relation for every pair.
"""
from collections import defaultdict

from public_addresses_from_disconnected_demands_with_paired_exclusions import (
    PairedPublic, Selector, check,
)


def reroute(positions, domain, forbidden, trace):
    """Repair each bad pair without changing either set of used sites."""
    slots = dict(positions)
    colors = sorted(slots)

    def good(i, x, y):
        return x in domain[i] and y in domain[i] and (x, y) not in forbidden[i]

    for t in colors:
        a, b = slots[t]
        if good(t, a, b):
            continue
        # Keep exactly k-2 eligible targets, even if all others are eligible.
        eligible = [i for i in colors if i != t and a in domain[i]][:len(colors)-2]
        incoming = {i: [l for l in colors if l != t and l != i and
                        good(l, slots[i][0], slots[l][1])] for i in eligible}
        i = max(eligible, key=lambda v: len(incoming[v]))
        x, y = slots[i]
        j = next(j for j in colors if j != t and j != i and y in domain[j]
                 and good(i, a, slots[j][1]) and good(t, slots[j][0], b))
        c, d = slots[j]
        l = next(l for l in incoming[i] if l != j and good(j, slots[l][0], y))
        e, f = slots[l]
        slots.update({t: (c, b), i: (a, d), j: (e, y), l: (x, f)})
        check(all(good(v, *slots[v]) for v in (t, i, j, l)))
        trace.append((t, i, j, l, len(incoming[i])))
    check(all(good(t, *slots[t]) for t in colors))
    return slots


class DifferentPartners(PairedPublic):
    """Subtype retaining the old public grammar except for partner conflicts."""

    def _read_conflicts(self, contacts):
        by_holes = defaultdict(dict)
        for t, sites in self.dom.items():
            by_holes[frozenset(set(self.sites)-sites)][self.side[t]] = t
        check(len(by_holes) == self.k and all(len(group) == 2 for group in by_holes.values()))
        self.mate = {group[1]: group[0] for group in by_holes.values()}
        self.forbidden = {t: set() for t in self.mate}
        incidence = defaultdict(set)
        for t, i, u, j in contacts:
            if not self.side[t]:
                t, i, u, j = u, j, t, i
            check(self.mate[t] == u)
            self.forbidden[t].add((i, j))
            incidence[t, i].add(j)
            incidence[u, j].add(i)
        self.degrees = tuple(max((len(neighbors) for (t, _), neighbors in incidence.items()
                                  if self.side[t] == s), default=0) for s in (1, 0))
        check(sum(self.degrees)+8 <= self.k)

    def place(self, a, *, ignore_pairs=False):
        initial = super().place(a, ignore_pairs=True)
        if ignore_pairs:
            return initial
        self.trace = []
        pairs = {t: (initial[t], initial[u]) for t, u in self.mate.items()}
        if self.degrees[0] >= self.degrees[1]:
            slots = reroute(pairs, self.dom, self.forbidden, self.trace)
        else:
            opposite = {t: (y, x) for t, (x, y) in pairs.items()}
            reversed_edges = {t: {(y, x) for x, y in es} for t, es in self.forbidden.items()}
            out = reroute(opposite, self.dom, reversed_edges, self.trace)
            slots = {t: (x, y) for t, (y, x) in out.items()}
        return {i: site for t, (x, y) in slots.items() for i, site in ((t, x), (self.mate[t], y))}


def public(clauses, index=0):
    try:
        return DifferentPartners(clauses).unrank(index)
    except (AssertionError, ValueError, KeyError, StopIteration, IndexError, TypeError):
        return None


def addresses(clauses, index=0):
    rows = tuple(map(tuple, clauses))
    word = public(rows, index)
    return None if word is None else tuple(Selector(word, rows, s) for s in (0, 1))
