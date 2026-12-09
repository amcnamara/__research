"""Recover indexed exact-cover choices by probing one positive triple and folding mutual implications."""

from collections import defaultdict, deque

import networkx as nx

from three_shore_exact_covers_from_equal_kernel_columns import (
    KernelDecision, exact_one_tests, kernel_signatures, match_exact_one_tests,
)


class LocalTables:
    def __init__(self, tests):
        self.tables = []
        self.incident = defaultdict(list)
        for scope, allowed in tests.items():
            support = [[0,0] for _ in scope]
            for digit, word in enumerate(sorted(allowed)):
                for j, bit in enumerate(word):
                    support[j][bit] |= 1 << digit
            index = len(self.tables)
            self.tables.append((scope, support, (1 << len(allowed))-1))
            for v in scope:
                self.incident[v].append(index)

    def propagate(self, initial, pending):
        """Forbid a value as soon as one incident table has no surviving tuple for it."""
        values = dict(initial)
        queue = deque(pending)
        while queue:
            scope, support, possible = self.tables[queue.popleft()]
            for j,v in enumerate(scope):
                if v in values:
                    possible &= support[j][values[v]]
            if not possible:
                return None
            for j,v in enumerate(scope):
                if v in values:
                    continue
                yes, no = possible & support[j][1], possible & support[j][0]
                if not yes or not no:
                    values[v] = int(bool(yes))
                    queue.extend(self.incident[v])
        return values


def fold_positive_probes(rows, names, pins, *, rounds=5, history=None):
    """Return the refined names and forced bits, or a witnessed inconsistency."""
    names = list(names)
    pins = dict(pins)
    for _ in range(rounds):
        tables = LocalTables(exact_one_tests(rows,names,pins))
        base = tables.propagate(pins, range(len(tables.tables)))
        if base is None:
            return None
        consequences = nx.DiGraph()
        consequences.add_nodes_from(names)
        forced = dict(base)
        for v in sorted(consequences):
            if v in base:
                continue
            values = tables.propagate({**base,v:1}, tables.incident[v])
            if values is None:
                forced[v] = 0
            else:
                consequences.add_edges_from((v,w) for w,bit in values.items() if bit and w not in base)
        components = sorted(nx.strongly_connected_components(consequences), key=min)
        label = {v:i for i,component in enumerate(components,1) for v in component}
        merged = [label[v] for v in names]
        merged_pins = {}
        for v,b in forced.items():
            j = label[v]
            if j in merged_pins and merged_pins[j] != b:
                return None
            merged_pins[j] = b
        if history is not None:
            history.append((len(components),len(merged_pins)))
        if merged == names and merged_pins == pins:
            break
        names, pins = merged, merged_pins
    return names, pins


def positive_probe_matching(q, triples, *, history=None):
    rows, signatures, dimension = kernel_signatures(triples,q)
    labels = {v:i for i,v in enumerate(sorted(set(signatures)),1)}
    names = [labels[s] for s in signatures]
    pins = {labels[0]:1} if 0 in labels else {}
    result = fold_positive_probes(rows,names,pins,rounds=3,history=history)
    if result is None:
        return KernelDecision("infeasible",None,dimension,len(labels),0,0)
    names, pins = result
    return match_exact_one_tests(rows,names,dimension,exact_one_tests(rows,names,pins))
