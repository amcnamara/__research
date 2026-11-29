"""Recover exact terminal path counts and construct matchings invisible to binary exchange."""

from collections import deque
from fractions import Fraction
from itertools import permutations
from math import prod

from alternating_cycles_on_diamond_matching_guides import MatchingSource, alternating_components, recombinant


def three_banks(k, length):
    if k < 1 or length < 2:
        raise ValueError("expected positive diamond count and off-diagonal length at least two")
    n = 3
    arcs = []
    for root in range(3):
        junctions = list(range(n, n+k+1))
        n += k+1
        arcs.extend(((root, junctions[0]), (junctions[-1], root)))
        for left, right in zip(junctions, junctions[1:]):
            for mid in (n, n+1):
                arcs.extend(((left, mid), (mid, right)))
            n += 2
    for root in range(3):
        for end in range(3):
            if end == root:
                continue
            path = [root, *range(n, n+length-1), end]
            n += length-1
            arcs.extend(zip(path, path[1:]))
    # At each terminal the first two incoming or outgoing choices are the loop and its bank.
    return MatchingSource(n, [(i, i) for i in range(n)]+arcs)


def odd(perm):
    return sum(x > y for i, x in enumerate(perm) for y in perm[i+1:]) % 2


class TerminalPaths:
    """Recognize three terminals and independently routed, acyclic private components."""

    def __init__(self, source):
        self.source = source
        n = source.size
        self.out = [[] for _ in range(n)]
        incoming = [[] for _ in range(n)]
        for i, j in source.arcs:
            self.out[i].append(j)
            incoming[j].append(i)
        if any(i not in self.out[i] for i in range(n)):
            raise ValueError("the path sampler requires a loop at each vertex")
        terminals = [i for i in range(n) if len(self.out[i]) == len(incoming[i]) == 4]
        if len(terminals) != 3:
            raise ValueError("expected three degree-four terminals")
        self.terminals = tuple(terminals)
        self.index = {v: i for i, v in enumerate(terminals)}
        private = set(range(n))-set(terminals)
        unseen = private.copy()
        while unseen:
            root = unseen.pop()
            todo = [root]
            starts, ends = set(), set()
            while todo:
                v = todo.pop()
                starts.update(i for i in incoming[v] if i in self.index)
                ends.update(i for i in self.out[v] if i in self.index)
                for w in (*incoming[v], *self.out[v]):
                    if w in unseen:
                        unseen.remove(w)
                        todo.append(w)
            if len(starts) != 1 or len(ends) != 1:
                raise ValueError("a private component has conflicting terminal endpoints")
        degree = {i: sum(j in private and j != i for j in incoming[i]) for i in private}
        todo = deque(i for i in private if degree[i] == 0)
        order = []
        while todo:
            i = todo.popleft()
            order.append(i)
            for j in self.out[i]:
                if j != i and j in private:
                    degree[j] -= 1
                    if not degree[j]:
                        todo.append(j)
        if len(order) != len(private):
            raise ValueError("private non-loop arcs must form a directed acyclic graph")
        self.paths = []
        for target in terminals:
            ways = [int(i == target) for i in range(n)]
            for v in reversed(order):
                ways[v] = sum(ways[j] for j in self.out[v] if j != v)
            self.paths.append(ways)
        self.counts = [[sum(ways[v] for v in self.out[i]) for ways in self.paths] for i in terminals]
        self.types = tuple(permutations(range(3)))
        self.mass = {pi: prod(self.counts[i][j] for i, j in enumerate(pi)) for pi in self.types}
        self.count = sum(self.mass.values())

    def with_digits(self, perm, digits):
        if perm not in self.mass or len(digits) != 3:
            raise ValueError("expected a terminal permutation and its three route indices")
        cover = list(range(self.source.size))
        for i, j in enumerate(perm):
            rank = digits[i]
            if not 0 <= rank < self.counts[i][j]:
                raise ValueError("private path index out of range")
            v, ways = self.terminals[i], self.paths[j]
            while True:
                for w in self.out[v]:
                    if w == v and v not in self.index:
                        continue
                    if rank < ways[w]:
                        cover[v] = w
                        v = w
                        break
                    rank -= ways[w]
                else:
                    raise AssertionError("a positive path count must have a successor")
                if v in self.index:
                    if self.index[v] != j:
                        raise AssertionError("path ended at the wrong terminal")
                    break
        return tuple(cover)

    def unrank(self, index, types=None):
        types = self.types if types is None else types
        if index < 0:
            raise ValueError("negative cover index")
        for pi in types:
            if index < self.mass[pi]:
                digits = []
                for i, j in enumerate(pi):
                    index, d = divmod(index, self.counts[i][j])
                    digits.append(d)
                return self.with_digits(pi, digits)
            index -= self.mass[pi]
        raise ValueError("cover index exceeds the selected type count")

    def coarse(self, cover):
        if len(cover) != self.source.size or len(set(cover)) != self.source.size:
            raise ValueError("expected a perfect matching")
        result = []
        for v in self.terminals:
            w = cover[v]
            while w not in self.index:
                if w == cover[w]:
                    raise ValueError("an entered private route cannot end at a loop")
                w = cover[w]
            result.append(self.index[w])
        return tuple(result)

    def uniform(self, rng):
        return self.unrank(rng.randrange(self.count))

    def parents(self):
        ident = (0, 1, 2)
        loops, first, last = [], [], []
        for i, root in enumerate(self.terminals):
            offset = 0
            bank = []
            for v in self.out[root]:
                count = self.paths[i][v]
                if v == root:
                    loops.append(offset)
                elif count:
                    bank.append((offset, offset+count-1))
                offset += count
            if len(bank) != 1:
                raise ValueError("expected one private bank entrance per terminal")
            first.append(bank[0][0])
            last.append(bank[0][1])
        return (self.with_digits(ident, loops), self.with_digits(ident, first),
                self.with_digits(ident, last), self.with_digits((1, 2, 0), (0, 0, 0)),
                self.with_digits((2, 0, 1), (0, 0, 0)))

    def realize_even(self, requested):
        """Produce a particular even cover by two-parent exchanges of the five canonical parents."""
        identity, first, last, plus, minus = self.parents()
        pi = self.coarse(requested)
        if pi != (0, 1, 2):
            if requested in (plus, minus):
                return requested
            raise ValueError("expected an even routed cover")
        cycles = alternating_components(first, last)
        selected = [c for c in cycles if all(requested[i] == last[i] for i in c)]
        assembled = recombinant(first, last, selected)
        cycles = alternating_components(assembled, identity)
        inactive = [c for c in cycles if all(requested[i] == identity[i] for i in c)]
        result = recombinant(assembled, identity, inactive)
        if result != requested:
            raise ValueError("the supplied parents do not span the requested bank pattern")
        return result

    def even_neighbor(self, requested):
        """Replace the transposition cycle by loops, preserving its fixed terminal's bank."""
        pi = self.coarse(requested)
        if not odd(pi):
            return self.realize_even(requested)
        parent = list(requested)
        for i, j in enumerate(pi):
            if i != j:
                v = self.terminals[i]
                while True:
                    parent[v] = v
                    v = requested[v]
                    if v in self.index:
                        break
        return self.realize_even(tuple(parent))

    def realize_with_three(self, requested):
        if not odd(self.coarse(requested)):
            return self.realize_even(requested)
        plus, minus = self.parents()[-2:]
        pool = (self.even_neighbor(requested), plus, minus)
        if any(all(p[i] != v for p in pool) for i, v in enumerate(requested)):
            raise ValueError("the requested matching uses an edge outside the selected union")
        return tuple(requested)

    def uniform_from_three(self, rng):
        return self.realize_with_three(self.uniform(rng))


class TerminalGuide:
    def __init__(self, paths, k):
        self.paths = paths
        self.odd_types = tuple(pi for pi in paths.types if odd(pi))
        self.even_types = tuple(pi for pi in paths.types if not odd(pi))
        self.odd_count = sum(paths.mass[pi] for pi in self.odd_types)
        self.even_count = paths.count-self.odd_count
        self.uniform_odd = Fraction(self.odd_count, paths.count)
        self.rare = k*self.uniform_odd**2
        if not 0 < self.rare < self.uniform_odd < 1:
            raise ValueError("the designated coarse sector must be suppressed")

    def draw(self, rng):
        rare = rng.randrange(self.rare.denominator) < self.rare.numerator
        types, amount = (self.odd_types, self.odd_count) if rare else (self.even_types, self.even_count)
        return self.paths.source.word(self.paths.unrank(rng.randrange(amount), types))

    def score(self, raw):
        if not self.paths.source.is_witness(raw):
            return Fraction(0)
        cover = [0]*self.paths.source.size
        for i, (u, v) in enumerate(self.paths.source.arcs):
            if raw >> i & 1:
                cover[u] = v
        return (self.rare/self.odd_count if odd(self.paths.coarse(cover))
                else (1-self.rare)/self.even_count)

    def uniform_by_thinning(self, rng):
        per_odd = self.rare/self.odd_count
        per_even = (1-self.rare)/self.even_count
        accept_even = per_odd/per_even
        while True:
            word = self.draw(rng)
            if self.score(word) == per_odd or rng.randrange(accept_even.denominator) < accept_even.numerator:
                return word
