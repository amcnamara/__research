"""Recognize the signed cost cells and generate optimal native words with fair pivot marginals."""

from recovering_signed_five_row_paths import recover_printed_junctions
from sampling_joint_loss_budgets_on_named_corner_cells import JointCornerBudgets
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


class FairOptimalPivots:
    def __init__(self, rows, common_bits=2):
        if common_bits not in (1, 2):
            raise ValueError("the constructor uses one or two common bits per cell")
        source = JointCornerBudgets(rows)
        self.source = source.source
        self.minimum = source.minimum
        self.groups = []
        for f in source.frames:
            a, b = f.a[:2], f.b[:2]
            if common_bits == 1:
                left, right = a[0] ^ b[0], a[1] ^ b[1]
                active = {p: int(p in b[0]) for p in left}
                active.update({p: int(p not in b[1]) for p in right})
                frames = [active]
            else:
                columns = b[0] | b[1]
                positive = {p: int(p in a[1]) for p in (a[0] | a[1])-columns}
                negative = {p: int(p in b[0]) for p in columns}
                frames = [positive, negative]
            for active in frames:
                self.groups.append({p: int(f.signs[p] < 0) ^ (1-v) for p, v in active.items()})
        self.free = sorted(self.source.model.pivots-set().union(*(g.keys() for g in self.groups)))

    def complete(self, common, private):
        if len(common) != len(self.groups) or len(private) != len(self.free):
            raise ValueError("the common and private bit vectors must have the measured sizes")
        if any(b not in (0, 1) for bits in (common, private) for b in bits):
            raise ValueError("all source coordinates must be Boolean")
        pivots = dict(zip(self.free, private))
        for g, bit in zip(self.groups, common):
            pivots.update({p: base ^ bit for p, base in g.items()})
        result = self.source.complete(pivots)
        if result.loss != self.minimum:
            raise ArithmeticError("the fair pivot backtrace missed the optimal loss")
        return result

    def draw(self, rng):
        return self.complete([rng.randrange(2) for _ in self.groups], [rng.randrange(2) for _ in self.free])

    def circuit(self):
        """H on one root per group, disjoint CNOT doubling, then the named X frame."""
        names = [sorted(g) for g in self.groups]
        layers = [[("H", p) for p in self.free+[group[0] for group in names]]]
        available = 1
        while any(len(group) > available for group in names):
            layers.append([("CX", old, new) for group in names
                           for old, new in zip(group[:available], group[available:2*available])])
            available *= 2
        frame = [("X", p) for g in self.groups for p, value in g.items() if value]
        if frame:
            layers.append(frame)
        return layers


def native_fair_optimum(printed, rng, common_bits=2):
    printed = tuple(tuple(row) for row in printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    sample = FairOptimalPivots(rows, common_bits).draw(rng)
    sample.word = _physical_word(printed, rows, decorated, mapping, sample.word, sample.loss)
    return sample
