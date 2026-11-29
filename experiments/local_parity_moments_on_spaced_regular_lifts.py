"""Read a specified Boolean parity moment by enumerating nearby connected row sets."""

from collections import defaultdict

from interpolating_a_basis_of_the_original_pivot_parities import odd_target


class LocalParityMoments:
    def __init__(self, clauses, row_cap):
        rows = tuple(tuple(row) for row in clauses)
        if type(row_cap) is not int or row_cap < 1:
            raise ValueError("a positive row representation budget is required")
        if any(len(r) != 3 or 0 in r or len(set(map(abs, r))) != 3 for r in rows):
            raise ValueError("expected proper signed ternary clauses")
        self.row_cap = row_cap
        self.names = sorted({abs(v) for row in rows for v in row})
        self.bit = {v: 1 << i for i, v in enumerate(self.names)}
        self.masks = [sum(self.bit[abs(v)] for v in row) for row in rows]
        self.phases = [(-1) ** odd_target(row) for row in rows]
        incident = defaultdict(set)
        for i, row in enumerate(rows):
            for v in row:
                incident[abs(v)].add(i)
        self.incident = incident
        self.adjacent = [set.union(*(incident[abs(v)] for v in row)) - {i}
                         for i, row in enumerate(rows)]

    def entry(self, sites):
        """Row expansion above one half makes short representations unique on the promised scopes."""
        sites = frozenset(sites)
        if not sites:
            return 1
        target = sum(self.bit[v] for v in sites)
        budget = min(self.row_cap, 2 * len(sites) - 1)
        starts = set.union(*(self.incident[v] for v in sites))
        pending = [(frozenset([i]), self.masks[i], self.phases[i]) for i in starts]
        seen = {group for group, _, _ in pending}
        pieces = {}
        while pending:
            group, boundary, phase = pending.pop()
            if boundary and boundary & target == boundary:
                prior = pieces.get(boundary)
                if prior is not None and prior[1] != phase:
                    raise ValueError("opposite signs represent the same local boundary")
                if prior is None or len(group) < prior[0]:
                    pieces[boundary] = len(group), phase
            if len(group) == budget:
                continue
            neighbors = set.union(*(self.adjacent[i] for i in group)) - group
            for j in neighbors:
                extended = group | {j}
                if extended not in seen:
                    seen.add(extended)
                    pending.append((extended, boundary ^ self.masks[j], phase * self.phases[j]))
        best = {0: (0, 1)}
        for piece, (cost, phase) in pieces.items():
            for used, (prior_cost, prior_phase) in tuple(best.items()):
                if used & piece or prior_cost + cost > budget:
                    continue
                merged = used | piece
                combined = prior_cost + cost, prior_phase * phase
                if merged not in best or combined[0] < best[merged][0]:
                    best[merged] = combined
        return best.get(target, (0, 0))[1]
