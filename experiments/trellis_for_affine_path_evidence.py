"""Compute exact product-reference switch weights and draw a conditioned syndrome word."""

import argparse
import json
import sys
from collections import deque
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import SystemRandom

from random_column_bases_on_affine_sat import columns_of
from readout_frontier import basis_insert


def row_graph(columns):
    supports, graph = [], {}
    for value in columns:
        rows = []
        while value:
            bit = value & -value
            rows.append(bit.bit_length()-1)
            value ^= bit
        supports.append(rows)
        for row in rows:
            graph.setdefault(row, set())
        for a, b in combinations(rows, 2):
            graph[a].add(b)
            graph[b].add(a)
    return supports, graph


def row_connected_order(columns):
    """Order columns by the BFS levels of the rows they touch."""
    supports, graph = row_graph(columns)

    def distances(root):
        depth = {root: 0}
        todo = deque([root])
        while todo:
            v = todo.popleft()
            for w in graph[v]:
                if w not in depth:
                    depth[w] = depth[v]+1
                    todo.append(w)
        return depth

    levels = {}
    for first in sorted(graph):
        if first in levels:
            continue
        initial = distances(first)
        root = max(initial, key=lambda v: (initial[v], -v))
        levels.update({v: (first, d) for v, d in distances(root).items()})
    return sorted(range(len(columns)), key=lambda i: min((levels[v] for v in supports[i]),
                                                         default=(-1, 0)))


def row_separator_order(columns, size):
    """Find recursively balanced row separators up to the stated size, or return None."""
    if size < 1:
        raise ValueError("The separator size must be positive")
    supports, graph = row_graph(columns)

    def components(vertices):
        unseen = set(vertices)
        groups = []
        while unseen:
            root = min(unseen)
            unseen.remove(root)
            todo, group = [root], {root}
            while todo:
                new = graph[todo.pop()] & unseen
                unseen.difference_update(new)
                group.update(new)
                todo.extend(new)
            groups.append(group)
        return groups

    def visit(vertices, indexes):
        if len(vertices) <= size:
            return indexes
        for count in range(min(size, len(vertices))+1):
            for sep in combinations(sorted(vertices), count):
                groups = components(vertices.difference(sep))
                if any(2*len(g) > len(vertices) for g in groups):
                    continue
                owner = {v: i for i, g in enumerate(groups) for v in g}
                local = [[] for _ in groups]
                result = []
                for j in indexes:
                    child = next((owner[v] for v in supports[j] if v in owner), None)
                    if child is None:
                        result.append(j)
                    else:
                        local[child].append(j)
                for g, part in zip(groups, local):
                    order = visit(g, part)
                    if order is None:
                        return None
                    result.extend(order)
                return result
        return None

    return visit(set(graph), list(range(len(columns))))


def checked_order(order, length):
    order = tuple(order)
    if len(order) != length or set(order) != set(range(length)):
        raise ValueError("The order must list every syndrome coordinate exactly once")
    return order


def profile(columns, order):
    """Return each span-intersection dimension and a suffix membership oracle."""
    order = checked_order(order, len(columns))
    pivots, born = {}, {}
    ranks = [0]*(len(order)+1)
    for i in reversed(range(len(order))):
        v = columns[order[i]]
        while v:
            top = v.bit_length()-1
            if top not in pivots:
                pivots[top] = v
                born[top] = i
                break
            v ^= pivots[top]
        ranks[i] = len(pivots)
    full_rank = ranks[0]
    prefix = {}
    widths = [0]
    for i, coordinate in enumerate(order):
        basis_insert(prefix, columns[coordinate])
        widths.append(len(prefix)+ranks[i+1]-full_rank)

    def in_suffix(v, position):
        while v:
            top = v.bit_length()-1
            if born.get(top, -1) < position:
                return False
            v ^= pivots[top]
        return True
    return widths, in_suffix


class SyndromeTrellis:
    def __init__(self, length, equations, probability, order=None, width_limit=None, row_separator_size=None):
        equations = list(equations)
        if length < 0 or any(mask < 0 or mask >> length or rhs not in (0, 1)
                             for mask, rhs in equations):
            raise ValueError("A binary check or its right-hand side is outside the stated system")
        p = Fraction(probability)
        if not 0 <= p <= 1:
            raise ValueError("The odd-bit probability must lie between zero and one")
        self.weights = p.denominator-p.numerator, p.numerator
        self.columns = columns_of(equations, length)
        self.rhs = sum(rhs << j for j, (_, rhs) in enumerate(equations))
        if order is None or row_separator_size is not None:
            candidates = [order] if order is not None else [range(length), row_connected_order(self.columns)]
            if row_separator_size is not None:
                separated = row_separator_order(self.columns, row_separator_size)
                if separated is not None:
                    candidates.append(separated)
            order = min(candidates, key=lambda o: max(profile(self.columns, o)[0]))
        self.order = checked_order(order, length)
        self.widths, suffix_member = profile(self.columns, self.order)
        if width_limit is not None and max(self.widths) > width_limit:
            raise ValueError(f"Certified width {max(self.widths)} exceeds limit {width_limit}")
        # A state is the remaining syndrome required from the unprocessed coordinates.
        layers = [{self.rhs} if suffix_member(self.rhs, 0) else set()]
        for i, j in enumerate(self.order):
            after = set()
            for s in layers[-1]:
                for bit, weight in enumerate(self.weights):
                    child = s ^ (self.columns[j] if bit else 0)
                    if weight and suffix_member(child, i+1):
                        after.add(child)
            layers.append(after)
        self.backward = [{} for _ in layers]
        if 0 in layers[-1]:
            self.backward[-1][0] = 1
        for i in reversed(range(length)):
            following = self.backward[i+1]
            col = self.columns[self.order[i]]
            self.backward[i] = {s: self.weights[0]*following.get(s, 0)
                                + self.weights[1]*following.get(s ^ col, 0) for s in layers[i]}
        self.total = self.backward[0].get(self.rhs, 0)

    @property
    def probability(self):
        return Fraction(self.total, sum(self.weights)**len(self.order))

    def branch_masses(self, coordinate):
        """Return masses of bit zero and one before division by the product denominator."""
        position = self.order.index(coordinate)
        forward = {self.rhs: 1} if self.total else {}
        for i, j in enumerate(self.order[:position]):
            following = {}
            for s, mass in forward.items():
                for bit, weight in enumerate(self.weights):
                    child = s ^ (self.columns[j] if bit else 0)
                    if weight and self.backward[i+1].get(child, 0):
                        following[child] = following.get(child, 0)+mass*weight
            forward = following
        suffix = self.backward[position+1]
        out = tuple(weight*sum(mass*suffix.get(s ^ (self.columns[coordinate] if bit else 0), 0)
                               for s, mass in forward.items()) for bit, weight in enumerate(self.weights))
        assert sum(out) == self.total
        return out

    def draw(self, rng=None):
        if not self.total:
            raise ValueError("The evidence has zero mass under this reference")
        rng = SystemRandom() if rng is None else rng
        remaining, word = self.rhs, 0
        for i, coordinate in enumerate(self.order):
            zero = self.weights[0]*self.backward[i+1].get(remaining, 0)
            if rng.randrange(self.backward[i][remaining]) >= zero:
                word |= 1 << coordinate
                remaining ^= self.columns[coordinate]
        assert remaining == 0
        return word


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("instance", type=Path, help="JSON with length, equations [mask,bit], probability and optional order")
    cli.add_argument("--coordinate", type=int, default=0, help="Zero-based edge to score")
    cli.add_argument("--width-limit", type=int)
    cli.add_argument("--row-separator-size", type=int, help="Also try recursively removing this many check rows")
    cli.add_argument("--draw", action="store_true")
    args = cli.parse_args()
    data = json.loads(args.instance.read_text())
    result = SyndromeTrellis(data["length"], data["equations"], data["probability"],
                             data.get("order"), args.width_limit, args.row_separator_size)
    answer = {"width": max(result.widths), "order": result.order,
              "evidence_probability": str(result.probability)}
    if result.total and result.order:
        zero, one = result.branch_masses(args.coordinate)
        answer["conditional_one_probability"] = str(Fraction(one, zero+one))
    if args.draw:
        answer["word"] = hex(result.draw())
    print(json.dumps(answer))
