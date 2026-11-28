"""Core cuts and minority depths measured on actual occurrence fibers."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F


@dataclass(frozen=True)
class BoundaryCounts:
    active: int
    cut: int
    pinned_or_guard: int
    core_mixed: int
    all_mixed: int
    depth_two: int
    depth_three: int
    work: int

    def charges(self, k):
        small_shore = min(self.active, 2*k-self.active)
        return (self.core_mixed - F(3, 10)*self.cut,
                self.core_mixed - F(small_shore, 14),
                self.all_mixed - F(3, 10)*self.pinned_or_guard - F(self.cut, 5))


class SplitBoundary:
    def __init__(self, model, k):
        self.model, self.k = model, k
        older = {v: name for name, fiber in model.fibers.items() for v in fiber}
        self.arcs = []
        for i in range(8*k, 16*k, 2):
            tail, head, _ = model.effective[i]
            self.arcs.append(((older[-tail]-1)//2, (older[head]-1)//2))
        if len(set(self.arcs)) != 4*k:
            raise ValueError("expected four disjoint directed matching lanes")
        self.masks = {v: sum(1 << (j-1) for j in fiber) for v, fiber in model.fibers.items()}
        self.work_masks = [(sum(1 << (v-1) for v in row if v > 0),
                            sum(1 << (-v-1) for v in row if v < 0))
                           for row in model.effective[:16*k]]

    def read(self, word):
        k = self.k
        ones = {v: (word & mask).bit_count() for v, mask in self.masks.items()}
        minorities = {v: min(n, len(self.model.fibers[v])-n) for v, n in ones.items()}
        active = {i for i in range(2*k) if ones[2*i+1] or ones[2*i+2]}
        local = sum(i in active or bool(ones[4*k+3*i+1] or ones[4*k+3*i+2]) for i in range(k))
        return BoundaryCounts(len(active), sum(u in active and v not in active for u, v in self.arcs),
                              local, sum(minorities[i] > 0 for i in range(1, 4*k+1)),
                              sum(x > 0 for x in minorities.values()), sum(x >= 2 for x in minorities.values()),
                              sum(x >= 3 for x in minorities.values()),
                              sum((word & pos) == 0 and (word & neg) == neg for pos, neg in self.work_masks))

    def literal_generator(self, word):
        """Three times the exact clock generator, including genuine clone holds."""
        bits = [(word >> j) & 1 for j in range(self.model.clones)]
        _, exits = self.model.projected(bits)
        before = self.read(word)
        result = Counter()
        for v, count in exits.items():
            if v is None:
                continue
            after = self.read(word ^ (1 << (v-1)))
            for key, old in vars(before).items():
                result[key] += count*(getattr(after, key)-old)
            small = lambda n: min(n, 2*self.k-n)
            result['small'] += count*(small(after.active)-small(before.active))
        return before, result
