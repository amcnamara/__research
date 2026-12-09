"""Compile one shared-NOT circuit for named perfect matchings on explicit graph inputs."""

from array import array
from dataclasses import dataclass
from itertools import combinations

from check_residue_and_shared_inverters_on_clique_permissions import layer_flags
from check_shared_negations_on_matching_products import dual_rails
from kleene_matching_on_partial_permissions import augmenting_matcher


class GateList:
    """Flat storage for literal binary gates; evaluations can pack multiple graph inputs."""

    def __init__(self, inputs):
        self.inputs = inputs
        self.ops = bytearray((0, 1))
        self.left = array("I", [0, 0])
        self.right = array("I", [0, 0])
        self.max_packed_wire = (1 << (8*self.left.itemsize))-1
        self.zero, self.one = inputs, inputs+1
        self.inversions = []

    def emit(self, op, a, b=0):
        wire = self.inputs + len(self.ops)
        if self.max_packed_wire is not None and wire > self.max_packed_wire:
            self.left, self.right = list(self.left), list(self.right)
            self.max_packed_wire = None
        self.ops.append(op)
        self.left.append(a)
        self.right.append(b)
        return wire

    def both(self, a, b):
        if a == self.zero or b == self.zero:
            return self.zero
        if a == self.one or a == b:
            return b
        if b == self.one:
            return a
        return self.emit(8, a, b)

    def either(self, a, b):
        if a == self.one or b == self.one:
            return self.one
        if a == self.zero or a == b:
            return b
        if b == self.zero:
            return a
        return self.emit(14, a, b)

    def gate(self, table, parents):
        if not parents:
            if table not in (0, 1):
                raise ValueError("expected a Boolean constant")
            return self.inputs + table
        if len(parents) == 1 and table == 1:
            wire = self.emit(2, parents[0])
            self.inversions.append(wire)
            return wire
        if len(parents) == 2 and table in (8, 14):
            return (self.both if table == 8 else self.either)(*parents)
        raise ValueError("expected a binary AND or OR, or a unary NOT")

    def fold(self, table, wires, identity):
        op = self.both if table == 8 else self.either
        out = self.inputs + identity
        for w in wires:
            out = op(out, w)
        return out

    def evaluate(self, inputs, universe):
        if len(inputs) != self.inputs:
            raise ValueError("wrong number of input wires")
        values = list(inputs)
        for op, a, b in zip(self.ops, self.left, self.right, strict=True):
            if op == 8:
                result = values[a] & values[b]
            elif op == 14:
                result = values[a] | values[b]
            elif op == 2:
                result = universe ^ values[a]
            else:
                result = universe if op else 0
            values.append(result)
        return values


def sorted_counts(c, wires):
    """Insertion comparators and the wiring needed to propagate output complements back."""
    ordered = list(wires)
    tape = []
    for end in range(1, len(wires)):
        for i in range(end-1, -1, -1):
            a, b = ordered[i:i+2]
            tape.append((i, a, b))
            ordered[i:i+2] = c.either(a,b), c.both(a,b)
    return [c.one, *ordered, c.zero], tape


def invert_sort(c, tape, neg_sorted):
    negatives = list(neg_sorted)
    for i, a, b in reversed(tape):
        neither, not_both = negatives[i:i+2]
        negatives[i:i+2] = (c.either(neither, c.both(b, not_both)),
                            c.either(neither, c.both(a, not_both)))
    return negatives


def skipped_edges(c, ends, raw, vertices):
    """A present edge is skipped by the greedy forest iff its ends already communicate."""
    reach = [[c.one if i == j else c.zero for j in range(vertices)] for i in range(vertices)]
    skipped = []
    for (a,b), edge in zip(ends, raw, strict=True):
        skipped.append(c.both(edge, reach[a][b]))
        # Snapshot the two rows before inserting this edge.
        at_a, at_b = reach[a][:], reach[b][:]
        for i, j in combinations(range(vertices), 2):
            through = c.either(c.both(at_a[i], at_b[j]), c.both(at_b[i], at_a[j]))
            reach[j][i] = reach[i][j] = c.either(reach[i][j], c.both(edge, through))
    return skipped, reach


def connectivity(c, ends, bits, vertices, omit):
    reach = [[c.one if i == j else c.zero for j in range(vertices)] for i in range(vertices)]
    for e, (a,b) in enumerate(ends):
        if e != omit:
            reach[a][b] = reach[b][a] = bits[e]
    for k in range(vertices):
        for i, j in combinations(range(vertices), 2):
            if k != i and k != j:
                reach[j][i] = reach[i][j] = c.either(reach[i][j], c.both(reach[i][k],reach[k][j]))
    return reach


def cycle_rails(c, ends, raw, skipped, not_skipped, vertices):
    forest = [c.both(x, keep) for x, keep in zip(raw, not_skipped, strict=True)]
    cyclic, noncyclic = [], []
    for e, (a,b) in enumerate(ends):
        reach = connectivity(c, ends, forest, vertices, omit=e)
        on_cycle, outside = skipped[e], not_skipped[e]
        for t, (i,j) in enumerate(ends):
            # A skipped chord hits a forest edge precisely when its ends
            # reach opposite sides of that edge in the forest with it removed.
            across = c.either(c.both(reach[a][i],reach[b][j]), c.both(reach[a][j],reach[b][i]))
            on_cycle = c.either(on_cycle, c.both(skipped[t], across))
            outside = c.both(outside, c.either(not_skipped[t], reach[i][j]))
        cyclic.append(c.both(raw[e], on_cycle))
        noncyclic.append(outside)
    return cyclic, noncyclic


def prefix_counts(c, wires, size):
    prefix = [[c.one] + [c.zero]*size]
    for wire in wires:
        last = prefix[-1]
        prefix.append([c.one] + [c.either(last[j], c.both(last[j-1], wire))
                                 for j in range(1, size+1)])
    return prefix


def small_hall_rails(c, n, bound, raw):
    """Positive tests for a PM with an edge forced or omitted, on small components."""
    can_take = list(raw)
    can_skip = [c.one]*(n*n)
    neighbors = {0: [c.zero]*n}
    for size in range(1, min(n, bound)+1):
        for rows in combinations(range(n), size):
            mask = sum(1 << i for i in rows)
            u = rows[0]
            prev = neighbors[mask ^ (1 << u)]
            current = [c.either(prev[j],raw[n*u+j]) for j in range(n)]
            neighbors[mask] = current
            prefix = prefix_counts(c, current, size)
            suffix = prefix_counts(c, reversed(current), size)
            for j in range(n):
                # Count neighbors other than j once for all potential row endpoints.
                enough = c.fold(14, (c.both(prefix[j][h], suffix[n-1-j][size-h])
                                      for h in range(size+1)), 0)
                for i in range(n):
                    e = n*i+j
                    if mask & (1 << i):
                        other = neighbors[mask ^ (1 << i)][j]
                        can_skip[e] = c.both(can_skip[e], c.either(enough, other))
                    else:
                        can_take[e] = c.both(can_take[e], enough)
    return can_take, can_skip


@dataclass
class MatchingProgram:
    circuit: GateList
    incidence: tuple
    ranks: list
    dense: int
    sparse: int
    reduced_positive: list
    reduced_negative: list
    bound: int


def compile_matching(n, bound=None, *, hall_builder=small_hall_rails):
    """Use at most bound rows per sparse Hall test; default to the exact inversion budget."""
    if n < 1:
        raise ValueError("expected a positive side")
    square = n*n
    dimension = (n-1)**2
    target = dimension.bit_length()
    if bound is None:
        bound = max(1, square - n + 2 - (1 << target))
    if not 1 <= bound <= n:
        raise ValueError("component bound must be between one and the side")
    b = n + bound - 1
    maximum = max(dimension, square-b)
    c = GateList(square)
    raw = list(range(square))
    ends = [(i,n+j) for i in range(n) for j in range(n)]
    skipped, reach = skipped_edges(c, ends, raw, 2*n)
    d_count, d_sort = sorted_counts(c, skipped)
    m_count, m_sort = sorted_counts(c, raw)
    thresholds = [c.either(d_count[j], m_count[min(square+1,j+b)])
                  for j in range(maximum+1)]
    ranks = layer_flags(c, thresholds, list(range(maximum+1)))
    below = [c.zero]
    for flag in ranks:
        below.append(c.either(below[-1], flag))

    def less(j):
        return below[max(0,min(j,maximum+1))]

    sparse = c.fold(14, (c.both(flag,d_count[r]) for r,flag in enumerate(ranks)), 0)
    has_predecessor = [c.fold(14, reach[i][:i], 0) for i in range(2*n)]
    dense = prefix_counts(c, has_predecessor, b+1)[-1][b+1]
    raw_no = invert_sort(c, m_sort, [less(j-b) for j in range(1,square+1)])
    not_skipped = invert_sort(c, d_sort, [less(j) for j in range(1,square+1)])
    cyclic, noncyclic = cycle_rails(c, ends, raw, skipped, not_skipped, 2*n)
    take, omit = hall_builder(c, n, bound, raw)
    yes, no = [], []
    for e in raw:
        sparse_yes = c.either(cyclic[e], take[e])
        sparse_no = c.both(noncyclic[e], omit[e])
        yes.append(c.either(c.both(dense,raw[e]), c.both(sparse,sparse_yes)))
        no.append(c.either(c.both(dense,raw_no[e]), c.both(sparse,sparse_no)))
    matcher, matching_bits = augmenting_matcher(n, return_witness=True)
    pairs = dual_rails(c, matcher, yes, no)
    return MatchingProgram(c, tuple(pairs[e][0] for e in matching_bits), ranks, dense, sparse,
                           yes, no, bound)
