"""One matching test per color pair, with at most two guard inputs and uses."""

from collections import Counter
from itertools import combinations

from one_guard_readouts_by_binary_group_products import truth, bits


class Choice:
    """Each entry allowed[i,j] lists admissible pairs of zero-based names."""
    def __init__(self, sizes, allowed):
        if len(sizes) < 2 or min(sizes) < 1:
            raise ValueError('need at least two nonempty classes')
        pairs = list(combinations(range(len(sizes)), 2))
        edges = {p: tuple(allowed[p]) for p in pairs}
        nodes = []
        selected = {}
        incidents = {(i, u): [] for i, n in enumerate(sizes) for u in range(n)}
        for i, j in pairs:
            if len(set(edges[i, j])) != len(edges[i, j]):
                raise ValueError('repeated pair')
            for a, (u, v) in enumerate(edges[i, j]):
                incidents[i, u].append((i, j, a, 0))
                incidents[j, v].append((i, j, a, 1))

        def node(inputs, bit=0):
            nodes.append((inputs, bit))
            return len(nodes)-1

        leaves = {}

        def fan(parent, requests):
            if not requests:
                return
            if len(requests) == 1:
                leaves[requests[0]] = node([parent])
                return
            mid = len(requests)//2
            for part in (requests[:mid], requests[mid:]):
                fan(node([parent]), part)

        def choose(parent, color, lo, hi):
            if lo+1 == hi:
                selected[color, lo] = parent
                fan(parent, incidents[color, lo])
                return
            mid = (lo+hi)//2
            left = node([parent])
            right = node([parent, left])
            # Left is already used by the right child.
            choose(node([left]), color, lo, mid)
            choose(right, color, mid, hi)

        for i, n in enumerate(sizes):
            choose(node([], 1), i, 0, n)
        # Retain a nonempty, but impossible, matching even for an empty list.
        for i, j in pairs:
            if not edges[i, j]:
                for side in (0, 1):
                    leaves[i, j, 0, side] = node([], 0)
        m = len(nodes)
        self.guards = []
        self.parents = []
        for inputs, offset in reversed(nodes):
            self.guards.append((sum(1 << (m-1-i) for i in inputs), offset))
            self.parents.append(None if not inputs else m-1-inputs[0])
        self.depths = [0]*m
        for i in reversed(range(m)):
            self.depths[i] = 1+max((self.depths[t] for t in bits(self.guards[i][0])), default=0)
        self.tests = [(0, 0, [(m-1-leaves[i, j, a, 0], m-1-leaves[i, j, a, 1])
                              for a in range(max(1, len(edges[i, j])))]) for i, j in pairs]
        self.selected = {(i, u): m-1-pos for (i, u), pos in selected.items()}
        self.sizes = sizes
        self.endpoints = {(i, j, a, side): m-1-pos
                          for (i, j, a, side), pos in leaves.items()}
        self.allowed = edges
        usage = Counter(i for mask, _ in self.guards for i in bits(mask))
        assert max(usage.values(), default=0) <= 2
        assert all(mask.bit_count() <= 2 for mask, _ in self.guards)
        assert len(set(self.endpoints.values())) == len(self.endpoints)
        assert all(not usage[v] for v in self.endpoints.values())

    def lift(self, labels):
        word = 0
        for i, j in self.allowed:
            index = self.allowed[i, j].index((labels[i], labels[j]))
            for side in (0, 1):
                t = self.endpoints[i, j, index, side]
                while t is not None:
                    word |= 1 << t
                    t = self.parents[t]
        assert self.decode(word) == tuple(labels)
        return word

    def decode(self, x):
        if not (0 <= x < 1 << len(self.guards)
                and all(truth(self.guards[i], x) for i in bits(x))
                and all(sum((x >> i) & (x >> j) & 1 for i, j in terms) % 2
                        for _, _, terms in self.tests)):
            raise ValueError('not a witness')
        labels = []
        for i, n in enumerate(self.sizes):
            u, = (u for u in range(n) if x >> self.selected[i, u] & 1)
            labels.append(u)
        assert all((labels[i], labels[j]) in block for (i, j), block in self.allowed.items())
        return tuple(labels)
