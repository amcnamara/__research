"""Two-direction linear messages on the acquired polar factors of a SAT join."""

from dataclasses import dataclass
from itertools import product

from centroid_factors_of_refactored_sat_joins import (
    FactoredJoin, _Factor, centroid_factors, units,
)
from semilinear_shift_grouping import bits, independent, linear, solver


def span(basis):
    return tuple(linear(basis, k) for k in range(1 << len(basis)))


def prefix_tree(order):
    current = order[0]
    for i in order[1:]:
        current = (current, i)
    return current


def infer_order(arcs):
    """Read path/cycle supports or a two-sided staircase from the signed residual."""
    n = len(arcs)
    sites = tuple(range(n))
    graph = [{j for j in sites if any(arcs[i][j]) or any(arcs[j][i])} for i in sites]
    if max(map(len, graph)) <= 2:
        rest = set(sites)
        order = []
        while rest:
            u = min(rest, key=lambda i: (len(graph[i] & rest), i))
            while True:
                rest.remove(u)
                order.append(u)
                if not graph[u] & rest:
                    break
                u = min(graph[u] & rest)
        return tuple(order)

    # In a staircase, any endpoint has just one outgoing functional.
    # The functional shared by an earlier vertex and the chosen endpoint
    # has multiplicity equal to the position of the current source.
    for end in sites:
        if len({arcs[end][j] for j in sites if j != end}) == 1:
            def index(i):
                if i == end:
                    return 0
                return sum(j != i and arcs[i][j] == arcs[i][end] for j in sites)
            if len({index(i) for i in sites}) == n:
                return tuple(sorted(sites, key=index))
    return sites  # All later widths are measured on the actual returned order.


@dataclass
class Cut:
    sites: frozenset
    mask: int
    inside: tuple
    outside: tuple
    children: tuple

    @property
    def width(self):
        return len(self.inside) + len(self.outside)


class Couplings:
    """Each local input is in its own basis. All outputs are in packed direct-sum coordinates."""

    def __init__(self, d, s, q, tree=None):
        self.rank = s
        projectors = centroid_factors(d, s, q, polar_only=True)
        self.inputs = [independent(a) for a, _ in projectors]
        outputs = [independent(b) for _, b in projectors]
        self.ranks = tuple(map(len, outputs))
        self.inverse = solver([v for group in outputs for v in group])[0]
        self.q = q
        self.shifts = tuple(sum(self.ranks[:i]) for i in range(len(outputs)))
        self.masks = tuple(((1 << r)-1) << h for r, h in zip(self.ranks, self.shifts))
        c = q(0)
        self.columns = [tuple(self.inverse(q(u) ^ c) & ~mask for u in group)
                        for group, mask in zip(self.inputs, self.masks)]
        self.linear_rank = len(independent(v for group in self.columns for v in group))
        self.arcs = [[tuple((v & m) >> shift for v in cols)
                      for m, shift in zip(self.masks, self.shifts)] for cols in self.columns]
        self.order = infer_order(self.arcs)
        if tree is None:
            tree = prefix_tree(self.order)
        self.tree = tree
        self.cuts = []
        self._read_tree()
        self.width = max(cut.width for cut in self.cuts)
        self.cache = {}

    def _read_tree(self):
        pending = [(self.tree, False)]
        stack, seen = [], set()
        n = len(self.inputs)
        # Bound the traversal even for a malformed supplied tree with shared subtrees.
        while pending:
            obj, finish = pending.pop()
            if type(obj) is int:
                if not 0 <= obj < n or obj in seen:
                    raise ValueError("bad factor index")
                sites, children = frozenset((obj,)), ()
                seen.add(obj)
            elif type(obj) is tuple and len(obj) == 2:
                if not finish:
                    if len(pending) > 3*n:
                        raise ValueError("invalid tree")
                    pending.extend(((obj, True), (obj[1], False), (obj[0], False)))
                    continue
                right, left = stack.pop(), stack.pop()
                sites = self.cuts[left].sites | self.cuts[right].sites
                children = left, right
            else:
                raise ValueError("expected leaf index or two child trees")
            mask = sum(self.masks[i] for i in sites)
            inc = independent(v & mask for i in range(n) if i not in sites for v in self.columns[i])
            out = independent(v & ~mask for i in sites for v in self.columns[i])
            stack.append(len(self.cuts))
            self.cuts.append(Cut(sites, mask, tuple(inc), tuple(out), children))
        if len(seen) != n or len(stack) != 1:
            raise ValueError("missing factors")

    def _leaf(self, cut):
        i, = cut.sites
        mask, shift = self.masks[i], self.shifts[i]
        inputs, out = self.inputs[i], self.columns[i]
        cells = {}
        for incoming, outgoing in product(span(cut.inside), span(cut.outside)):
            def residual(x, target=incoming, image=outgoing):
                equation = (self.inverse(self.q(linear(inputs, x))) ^ target) & mask
                return linear(out, x) ^ image, equation >> shift
            local = _Factor(len(inputs), self.ranks[i], residual)
            count = local.count()
            if count:
                cells[incoming, outgoing] = (count, local)
        return cells

    def _merge(self, cut):
        a, b = cut.children
        left, right = self.cuts[a], self.cuts[b]
        cells = {}
        for i, u, v in product(span(cut.inside), span(left.outside), span(right.outside)):
            child1 = ((i ^ v) & left.mask, u)
            child2 = ((i ^ u) & right.mask, v)
            if child1 not in self.cache[a] or child2 not in self.cache[b]:
                continue
            mass = self.cache[a][child1][0]*self.cache[b][child2][0]
            key = i, (u ^ v) & ~cut.mask
            old, choices = cells.get(key, (0, []))
            choices.append((mass, child1, child2))
            cells[key] = old + mass, choices
        return cells

    def count(self):
        if not self.cache:
            for k, cut in enumerate(self.cuts):
                self.cache[k] = self._merge(cut) if cut.children else self._leaf(cut)
        return self.cache[len(self.cuts)-1].get((0, 0), (0, None))[0]

    def unrank_bits(self, index):
        if not 0 <= index < self.count():
            raise IndexError("no such residual word")
        word = 0
        stack = [(len(self.cuts)-1, (0, 0), index)]
        while stack:
            k, key, digit = stack.pop()
            cut = self.cuts[k]
            _, payload = self.cache[k][key]
            if not cut.children:
                i, = cut.sites
                word ^= linear(self.inputs[i], payload.unrank_bits(digit))
                continue
            left, right = cut.children
            for weight, lstate, rstate in payload:
                if digit < weight:
                    first, second = divmod(digit, self.cache[right][rstate][0])
                    stack.extend(((left, lstate, first), (right, rstate, second)))
                    break
                digit -= weight
            else:
                raise ArithmeticError("missing backtrace")
        assert self.q(word) == 0
        return word


class CoupledJoin(FactoredJoin):
    """Build a polynomial-size cut description. Inspect the width before calling count()."""

    def __init__(self, boundary, blocks, *, tree=None):
        self.tree = tree
        self.network = None
        super().__init__(boundary, blocks)

    def _factorize(self, d, s, q):
        self.network = Couplings(d, s, q, self.tree)
        return [(units(d), self.network)]

    @property
    def width(self):
        return 0 if self.network is None else self.network.width

    @property
    def ranks(self):
        return () if self.network is None else self.network.ranks

    def scalar_witness(self):
        """Earlier Schur choice on acquired two-input scalar factors, without any count."""
        net = self.network
        if not net or any(r != 1 for r in net.ranks) or any(len(x) != 2 for x in net.inputs):
            raise ValueError("expected only two-input scalar polar factors")
        packed = lambda x: net.inverse(net.q(x))
        first, second = zip(*net.inputs)
        constant = packed(0)
        cols = []
        u = 0
        for i, b in enumerate(second):
            column = packed(b) ^ constant
            mask = (2 << i)-1
            # Exactly one of the two completions extends the invertible prefix.
            if len(independent(v & mask for v in (*cols, column))) < i+1:
                u ^= first[i]
                column ^= 1 << i
            cols.append(column)
        solve, kernel = solver(cols)
        assert not kernel
        word = u ^ linear(second, solve(packed(u)))
        assert not net.q(word)
        return self._restore(word, 0)
