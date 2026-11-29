"""Run the original printed repair with optional restrictions on actual core transmissions."""

from collections import Counter
from dataclasses import dataclass

from matched_cell_renewals_in_the_split_walk import MatchedCells
from quiet_clone_flips_on_split_cycles import CloneState


def extend_ancestry(parts, target, limit):
    """Append one visited cell to the ordered components of a single ancestor path."""
    bit = 1 << target
    if parts[-1] & bit:
        return parts
    suffix = 0
    for j in range(len(parts)-1, -1, -1):
        suffix |= parts[j]
        if parts[j] & bit:
            return parts[:j]+(suffix,) if suffix.bit_count() <= limit else None
    return parts+(bit,)


class TransmissionGraph:
    """Maintain the size of every strongly connected component under accepted arcs."""

    def __init__(self, size, limit):
        if not 1 <= limit <= size:
            raise ValueError("the component limit must be between one and the number of cells")
        self.limit = limit
        self.reach = [1 << i for i in range(size)]
        self.allowed = set()
        self.blocked = set()

    def merged(self, source, target):
        if not self.reach[target] & (1 << source):
            return 0
        predecessors = sum(1 << i for i, reached in enumerate(self.reach) if reached & (1 << source))
        return self.reach[target] & predecessors

    def eligible(self, source, target):
        edge = source, target
        if edge in self.allowed:
            return True
        if edge in self.blocked:
            return False
        if self.merged(source, target).bit_count() <= self.limit:
            return True
        self.blocked.add(edge)
        return False

    def admit(self, source, target):
        edge = source, target
        if edge in self.allowed:
            return True
        if not self.eligible(source, target):
            return False
        end = self.reach[target]
        for i, reached in enumerate(self.reach):
            if reached & (1 << source):
                self.reach[i] |= end
        self.allowed.add(edge)
        return True


@dataclass(frozen=True)
class Observation:
    steps: int
    clock: float
    loss: int
    vetoes: int
    greatest_hop_count: int


class LabelledRepair:
    """The full native word and the hop count of each live core occurrence's ancestry."""

    def __init__(self, model, initial, k, *, component_limit=None, hop_limit=None, lineage_limit=None):
        if len(initial) not in (model.clones, model.sites):
            raise ValueError("expected all clone bits or a complete word")
        if hop_limit is not None and hop_limit < 0 or lineage_limit is not None and not 1 <= lineage_limit <= k:
            raise ValueError("invalid hop or lineage-component limit")
        self.model = model
        self.cells = MatchedCells(model, k)
        self.state = CloneState(model, initial)
        self.hop_limit = hop_limit
        self.lineage_limit = lineage_limit
        self.flow = TransmissionGraph(k, k if component_limit is None else component_limit)
        self.age = [0 if bit and is_core else -1 for bit, is_core in zip(self.state.bits, self.cells.core)]
        self.parts = (None if lineage_limit is None else
                      [(1 << self.cells.cell[i],) if a >= 0 else () for i, a in enumerate(self.age)])
        self.crossings = {}
        for j in range(8*k, 16*k):
            tail, head, _ = model.effective[j]
            parent = -tail-1
            target = self.cells.cell[head-1]
            if self.cells.cell[parent] != target:
                self.crossings[j] = parent, target
        self.pads = list(initial[model.clones:]) if len(initial) == model.sites else [0]*(model.sites-model.clones)
        self.pad_at = {}
        for printed, row in zip(model.packet, model.printed):
            if len(model.effective[printed]) == 2:
                self.pad_at[printed] = abs(row[2])-model.clones-1
        self.failed = [j for j, count in enumerate(self.state.true) if count == 0]
        self.slot = {j: pos for pos, j in enumerate(self.failed)}
        self.steps = self.vetoes = self.max_age = 0
        self.clock = 0.

    def full_word(self):
        return self.state.bits + self.pads

    def inherit(self, parent, target):
        source = self.cells.cell[parent]
        age = self.age[parent] + (source != target)
        child = self.parts[parent] if self.parts is not None else ()
        if source != target:
            if self.hop_limit is not None and age > self.hop_limit:
                return None
            if self.parts is not None:
                child = extend_ancestry(child, target, self.lineage_limit)
                if child is None:
                    return None
            if not self.flow.eligible(source, target):
                return None
        return age, child

    def update(self, j, mark):
        if self.state.true[j] or not 0 <= mark < 3:
            raise ValueError("expected one of the three marked choices at a failed row")
        self.steps += 1
        row = self.state.rows[j]
        if mark == len(row):
            self.pads[self.pad_at[j]] ^= 1
            return
        lit = row[mark]
        i = abs(lit)-1
        if self.cells.core[i]:
            if lit > 0:
                parent = -row[0]-1
                if parent < 0 or not self.cells.core[parent] or self.age[parent] < 0:
                    raise AssertionError("a positive core birth needs its unique live printed parent")
                source, target = self.cells.cell[parent], self.cells.cell[i]
                inherited = self.inherit(parent, target)
                if inherited is None:
                    self.vetoes += 1
                    return
                age, child = inherited
                if source != target:
                    self.flow.admit(source, target)
                self.age[i] = age
                if self.parts is not None:
                    self.parts[i] = child
                self.max_age = max(self.max_age, age)
            else:
                self.age[i] = -1
                if self.parts is not None:
                    self.parts[i] = ()
        self.state.flip(i)
        for index, _ in self.state.rows_at[i]:
            if self.state.true[index] == 0 and index not in self.slot:
                self.slot[index] = len(self.failed)
                self.failed.append(index)
            elif self.state.true[index] and index in self.slot:
                pos = self.slot.pop(index)
                last = self.failed.pop()
                if pos < len(self.failed):
                    self.failed[pos] = last
                    self.slot[last] = pos

    def run(self, rng, budget):
        while self.failed and self.steps < budget:
            self.clock += rng.expovariate(len(self.failed))
            self.update(rng.choice(self.failed), rng.randrange(3))
        return Observation(self.steps, self.clock, self.state.loss, self.vetoes, self.max_age)

    def priced_pass(self, rng, cutoff, budget):
        """Sample eligible registered choices; their product prices the original no-veto event."""
        if cutoff <= 0 or budget < 0:
            raise ValueError("expected a positive cutoff and nonnegative choice budget")
        factors = Counter()
        eligible_steps = 0
        while self.state.loss >= cutoff and eligible_steps < budget:
            blocked = {j for j in self.failed if j in self.crossings and self.inherit(*self.crossings[j]) is None}
            total = 3*self.state.loss
            if blocked:
                factors[total-2*len(blocked), total] += 1
            while True:
                j, mark = rng.choice(self.failed), rng.randrange(3)
                if j not in blocked or mark == 0:
                    break
            self.update(j, mark)
            eligible_steps += 1
        return self.state.loss < cutoff, eligible_steps, factors
