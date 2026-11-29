"""Exact normalized frontier laws on a bipolar order of a four-digit addition network."""

from collections import defaultdict
from fractions import Fraction as F

from root_support_on_mixed_quaternary_additions import (
    CertifiedTreeDraw, ClosedQuaternaryLaw, DIGITS, quotient, suppress_regions, transpose,
)


def _increments(law, slot, noise):
    result = defaultdict(F)
    for state, mass in law.items():
        for delta, chance in enumerate(noise):
            if chance:
                changed = list(state)
                changed[slot] = (changed[slot]+delta) % 4
                result[tuple(changed)] += mass*chance
    return dict(result)


def edge_step(law, matrix, slot, destination, *, pivot):
    """Append the destination if new. A pivot solves and drops the current site."""
    updated = defaultdict(F)
    for state, mass in law.items():
        source_values = ((-state[slot]) % 4,) if pivot else DIGITS
        for x in source_values:
            for y, chance in enumerate(matrix[x]):
                if not chance:
                    continue
                changed = list(state)
                if destination is None:
                    changed.append(y)
                else:
                    changed[destination] = (changed[destination]+y) % 4
                if pivot:
                    del changed[slot]
                else:
                    changed[slot] = (changed[slot]+x) % 4
                updated[tuple(changed)] += mass*chance/(1 if pivot else 4)
    return dict(updated)


def root_on_order(charges, edges, order):
    """The final four probabilities are for the original spanning-tree trial."""
    order = tuple(order)
    rank = {v:i for i,v in enumerate(order)}
    if not order or len(rank) != len(order) or set(order) != set(charges):
        raise ValueError("expected every vertex exactly once")
    later = {v:[] for v in charges}
    for (u,v), matrix in edges.items():
        if rank[u] > rank[v]:
            u, v, matrix = v, u, transpose(matrix)
        later[u].append((v,matrix))
    active = [order[0]]
    law = {(0,):F(1)}
    width = 1
    minimum = min(x for noise in charges.values() for x in noise if x)
    for pos, v in enumerate(order):
        if v not in active:
            raise ValueError("a noninitial vertex has no earlier neighbor")
        slot = active.index(v)
        law = _increments(law, slot, charges[v])
        if pos == len(order)-1:
            break
        outgoing = later[v]
        if not outgoing:
            raise ValueError("a nonfinal vertex has no later neighbor")
        # Pivoting into a new site avoids one temporary frontier coordinate.
        outgoing = sorted(outgoing, key=lambda e:(e[0] not in active,rank[e[0]]))
        for i,(w,matrix) in enumerate(outgoing):
            pivot = i == len(outgoing)-1
            dest = active.index(w) if w in active else None
            law = edge_step(law,matrix,slot,dest,pivot=pivot)
            if dest is None:
                active.append(w)
            if pivot:
                del active[slot]
            width = max(width,len(active))
            minimum = min(minimum, *(F(x)/4 for row in matrix for x in row if x))
    assert active == [order[-1]] and sum(law.values()) == 1
    return tuple(law.get((x,),F()) for x in DIGITS), width, minimum


def ear_order(charges, edges):
    """Insert a path through unplaced vertices between two ordered attachments."""
    if len(charges) == 1:
        return tuple(charges)
    first, last = next(iter(edges))
    order = [first,last]
    adjacent = {v:set() for v in charges}
    for u,v in edges:
        adjacent[u].add(v)
        adjacent[v].add(u)
    while len(order)<len(charges):
        placed = set(order)
        start = next(v for v in order if adjacent[v]-placed)
        previous = {v:start for v in sorted(adjacent[start]-placed)}
        queue = list(previous)
        finish = None
        for v in queue:
            targets = (adjacent[v] & placed)-{start}
            if targets:
                finish = (v,min(targets))
                break
            for w in sorted(adjacent[v]-placed-previous.keys()):
                previous[w] = v
                queue.append(w)
        if finish is None:
            raise ValueError("the unplaced region lacks two ordered attachments")
        v, end = finish
        path = []
        while v != start:
            path.append(v)
            v = previous[v]
        i,j = order.index(start), order.index(end)
        if i<j:
            path.reverse()
        insert = min(i,j)+1
        order[insert:insert] = path
    return tuple(order)


class BipolarRootLaw(CertifiedTreeDraw):
    def __init__(self, rows, order=None, *, names=None, suppress=False):
        self.law = ClosedQuaternaryLaw(rows,names=names)
        graph = quotient(self.law)
        if suppress:
            graph = suppress_regions(*graph)
        self.order = ear_order(*graph) if order is None else tuple(order)
        self.residual, self.width, self.step_floor = root_on_order(*graph,self.order)
        if not self.residual[0]:
            raise ValueError("the closed source has no witness")
