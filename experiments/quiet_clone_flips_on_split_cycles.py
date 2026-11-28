"""Quiet clone rates and directed descent creation on genuine split ternary rows."""

from dataclasses import dataclass
from math import exp


class CloneState:
    """Keep the failed incident-row multiplicities under individual clone flips."""

    def __init__(self, model, word):
        self.bits = list(word[:model.clones])
        self.rows = model.effective
        self.n = model.clones
        self.rows_at = [[] for _ in self.bits]
        self.a = [0]*self.n
        self.true = []
        self.loss = 0
        for j, row in enumerate(self.rows):
            count = sum(self.bits[abs(v)-1] ^ (v < 0) for v in row)
            self.true.append(count)
            self.loss += count == 0
            for v in row:
                i = abs(v)-1
                self.rows_at[i].append((j, 1 if v > 0 else -1))
                self.a[i] += count == 0
        self.prev = [None]*self.n
        self.next = [None]*self.n
        for fiber in model.fibers.values():
            if len(fiber) < 3:
                raise ValueError("need occurrence cycles of length at least three")
            for left, right in zip(fiber, fiber[1:]+fiber[:1]):
                self.next[left-1] = right-1
                self.prev[right-1] = left-1
        self.affected = []
        for incident in self.rows_at:
            if len(incident) != 3:
                raise ValueError("need one work row and two cycle rows per clone")
            touched = {abs(v)-1 for j, _ in incident for v in self.rows[j]}
            self.affected.append(tuple(sorted(touched | {self.prev[v] for v in touched})))
        counts = [self.edge(i) for i in range(self.n)]
        self.descents = sum(c for c, _ in counts)
        self.quiet = sum(q for _, q in counts)

    def edge(self, i):
        j = self.next[i]
        left, right = self.bits[i], self.bits[j]
        if left != right:
            return left, 0
        return 0, int(self.a[j if left else i] == 0)

    def flip(self, i):
        affected = self.affected[i]
        for edge in affected:
            c, q = self.edge(edge)
            self.descents -= c
            self.quiet -= q
        delta = 1-2*self.bits[i]
        self.bits[i] ^= 1
        for j, sign in self.rows_at[i]:
            old = self.true[j]
            self.true[j] += sign*delta
            change = int(self.true[j] == 0)-int(old == 0)
            if change:
                self.loss += change
                for v in self.rows[j]:
                    self.a[abs(v)-1] += change
        for edge in affected:
            c, q = self.edge(edge)
            self.descents += c
            self.quiet += q

    def descent_drift3(self):
        work_isolated = sum(self.a[i] == 2 and self.bits[self.prev[i]] != bit
                            and self.bits[self.next[i]] != bit for i, bit in enumerate(self.bits))
        return self.n-4*self.descents-self.quiet-work_isolated

    def reverse_only_threshold(self, i):
        """Add just the mandatory reverse of each native one-way edge."""
        if self.a[i]:
            return 2*self.a[i]
        return int(any(self.true[j] == 1 and self.bits[i] == (sign > 0)
                       for j, sign in self.rows_at[i]))

    def flip_threshold(self, i, completed):
        """Quarter-probabilities at a rate-2/3 proposal clock per clone."""
        return (1 << self.a[i]) if completed else 2*self.a[i]


@dataclass(frozen=True)
class Window:
    start: float
    end: float
    loss: int
    descents: int
    quiet: int
    average_quiet: float


def observe(state, rng, endpoints, width, completed=False):
    """Integrate the actual quiet-opportunity count over each requested window."""
    boundaries = sorted({t for end in endpoints for t in (end-width, end)})
    if not boundaries or boundaries[0] < 0 or width <= 0:
        raise ValueError("expected positive observation windows after initialization")
    clock = 0.
    next_mark = rng.expovariate(2*state.n/3)
    history = {}
    running = 0.
    observations = []
    for boundary in boundaries:
        while next_mark < boundary:
            decay = exp(-2*(next_mark-clock))
            running = decay*running+(1-decay)*state.quiet
            clock = next_mark
            i = rng.randrange(state.n)
            if rng.randrange(4) < state.flip_threshold(i, completed):
                state.flip(i)
            next_mark += rng.expovariate(2*state.n/3)
        decay = exp(-2*(boundary-clock))
        running = decay*running+(1-decay)*state.quiet
        clock = boundary
        history[boundary] = running
        if boundary in endpoints:
            tail = exp(-2*width)
            average = (running-tail*history[boundary-width])/(1-tail)
            observations.append(Window(boundary-width, boundary, state.loss,
                                       state.descents, state.quiet, average))
    return observations
