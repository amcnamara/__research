"""Exact color-count simulation on distinct signed four-site clique directions."""

from collections import Counter, defaultdict
from dataclasses import dataclass

from networkx.utils import UnionFind

from affine_heat_bath_on_received_signed_marks import PENALTY, all_closed, power_bounds


def _resolve_threshold(prefix, bits, penalty, exponent, rng):
    guard = exponent.bit_length() + 6
    while True:
        low, high = power_bounds(penalty, exponent, bits + guard)
        if (prefix + 1) << guard <= low:
            return True
        if prefix << guard >= high:
            return False
        prefix = (prefix << 32) | rng.getrandbits(32)
        bits += 32


def closed_count(population, exponent, penalty, rng):
    """Independent coins of probability penalty**exponent, using one common threshold."""
    if population == 0 or exponent == 0:
        return population
    bits = 48
    guard = exponent.bit_length()+6
    low, high = power_bounds(penalty, exponent, bits+guard)
    sure = low >> guard
    possible = (high + (1 << guard)-1) >> guard
    if sure == possible:
        return sum(rng.getrandbits(bits) < sure for _ in range(population))
    count = 0
    for _ in range(population):
        prefix = rng.getrandbits(bits)
        if prefix < sure or (prefix < possible and
                             _resolve_threshold(prefix, bits, penalty, exponent, rng)):
            count += 1
    return count


def homogeneous_components(bulk, terminals, omitted, penalty, rng):
    """Explore complete same-color bonds with a few missing terminal-terminal pairs."""
    remaining = set(terminals)
    while bulk or remaining:
        if remaining:
            frontier = {remaining.pop()}
            new_bulk = 0
        else:
            bulk -= 1
            frontier = set()
            new_bulk = 1
        reached = set(frontier)
        reached_bulk = new_bulk
        while frontier or new_bulk:
            size = new_bulk + len(frontier)
            closed = closed_count(bulk, size, penalty, rng)
            following = set()
            for terminal in sorted(remaining):
                eligible = size - len(frontier & omitted[terminal])
                if not all_closed(penalty, eligible, rng):
                    following.add(terminal)
            new_bulk, bulk = bulk-closed, closed
            reached_bulk += new_bulk
            reached |= following
            remaining -= following
            frontier = following
        yield reached_bulk, reached


@dataclass(frozen=True)
class CliqueSweep:
    initial_errors: int
    final_errors: int
    marks: int
    fresh_rank: int
    initial_ones: tuple
    final_ones: tuple


class SwitchedCliques:
    def __init__(self, size, skeleton, reversals=()):
        """Use one disjoint deleted edge in each cell per incident skeleton contact."""
        skeleton = tuple(skeleton)
        if size < 3 or not skeleton:
            raise ValueError("expected clique size at least three and a nonempty skeleton")
        self.size = size
        self.deleted = set()
        self.external = set()
        sockets = Counter()
        for a, b in skeleton:
            if a == b:
                raise ValueError("a skeleton contact must join distinct cells")
            i, j = 2*sockets[a], 2*sockets[b]
            sockets.update((a, b))
            for cell, position in ((a, i), (b, j)):
                self.deleted.add(((cell, position), (cell, position+1)))
            for side in range(2):
                self.external.add(tuple(sorted(((a, i+side), (b, j+side)))))
        self.cells = tuple(sorted(sockets))
        if self.cells != tuple(range(len(self.cells))) or any(2*d > size for d in sockets.values()):
            raise ValueError("cell IDs must be consecutive and have sufficient distinct sockets")
        connected = UnionFind(self.cells)
        for a, b in skeleton:
            connected.union(a, b)
        if len({connected[a] for a in self.cells}) != 1:
            raise ValueError("expected a connected skeleton")
        self.reversed = {tuple(sorted(edge)) for edge in reversals}
        if any(a == b or a[0] not in sockets or b[0] not in sockets or
               min(a[1], b[1]) < 0 or max(a[1], b[1]) >= size or
               (a[0] != b[0] and (a, b) not in self.external) or (a, b) in self.deleted
               for a, b in self.reversed):
            raise ValueError("reversals must name distinct vertices on actual clique-graph edges")
        self.special = defaultdict(set)
        self.omitted = defaultdict(set)
        for a, b in self.deleted | self.external | self.reversed:
            self.special[a[0]].add(a[1])
            self.special[b[0]].add(b[1])
        for a, b in self.deleted | self.reversed:
            if a[0] == b[0]:
                self.omitted[a].add(b[1])
                self.omitted[b].add(a[1])
        self.marks = len(self.cells)*size*(size-1)//2

    def errors(self, counts, bits):
        number = sum(z*(self.size-z) for z in counts)
        number -= sum(bits[a] ^ bits[b] for a, b in self.deleted)
        number += sum(bits[a] ^ bits[b] for a, b in self.external)
        number += sum(1-2*(bits[a] ^ bits[b]) for a, b in self.reversed)
        return number

    def fair_sweep(self, rng, penalty=PENALTY):
        initial = {}
        counts = []
        parts = []
        origin = {}
        for cell in self.cells:
            specials = self.special[cell]
            bulk = self.size - len(specials)
            ones = rng.getrandbits(bulk).bit_count()
            for v in sorted(specials):
                initial[cell, v] = rng.getrandbits(1)
            counts.append(ones + sum(initial[cell, v] for v in specials))
            omitted = {v: self.omitted[cell, v] for v in specials}
            for value, number in ((0, bulk-ones), (1, ones)):
                terminals = [v for v in specials if initial[cell, v] == value]
                for bulk_size, reached in homogeneous_components(number, terminals, omitted,
                                                                  penalty, rng):
                    i = len(parts)
                    for v in reached:
                        origin[cell, v] = i
                    parts.append((cell, value, bulk_size + len(reached)))
        union = UnionFind(range(len(parts)))
        for a, b in sorted(self.external | self.reversed):
            if initial[a] ^ initial[b] == int((a, b) in self.reversed):
                if not all_closed(penalty, 1, rng):
                    union.union(origin[a], origin[b])
        flips = {root: rng.getrandbits(1) for root in sorted({union[i] for i in range(len(parts))})}
        final = [0]*len(self.cells)
        for i, (cell, value, size) in enumerate(parts):
            if value ^ flips[union[i]]:
                final[cell] += size
        bits = {v: value ^ flips[union[origin[v]]] for v, value in initial.items()}
        return CliqueSweep(self.errors(counts, initial), self.errors(final, bits), self.marks,
                           len(flips)-1, tuple(counts), tuple(final))
