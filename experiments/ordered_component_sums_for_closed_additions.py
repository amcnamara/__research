"""Exact witness counts on a supplied order of aligned addition components."""

from dataclasses import dataclass
from operator import index as integer_index
from random import SystemRandom


def _shift(state, increments, sign):
    values = list(state)
    for slot, value in increments:
        values[slot] = (values[slot] + sign * value) % 4
    return tuple(values)


@dataclass
class _DigitStep:
    edge: int
    increments: tuple
    before: dict


@dataclass
class _ComponentStep:
    digits: list
    keep: tuple
    target: tuple


class OrderedComponentSums:
    """Count and uniformly draw digit solutions of a ClosedQuaternaryLaw.

    The supplied order lists component IDs, i.e. indices into law.roots.
    Width counts processed components with a neighbor still to come. Within
    one component visit there are at most 4**(width+1) residual vectors,
    regardless of how many registers meet the same pair of components.
    """

    def __init__(self, law, order):
        self.law = law
        self.order = tuple(order)
        size = len(law.roots)
        if len(self.order) != size or set(self.order) != set(range(size)):
            raise ValueError("expected a permutation of the aligned component IDs")
        position = {component: i for i, component in enumerate(self.order)}
        last = position.copy()
        registers = [[] for _ in self.order]
        for edge, deltas in zip(law.free, law.contributions, strict=True):
            # A register internal to an aligned component already has its two
            # signed contributions combined in that component's residue.
            ends = tuple(dict.fromkeys(law.owner[v] for v, _ in law.graph.uses[edge]))
            visit = max(position[c] for c in ends)
            registers[visit].append((edge, ends, deltas))
            for c in ends:
                last[c] = max(last[c], visit)

        self.width = 0
        self.max_states = 1
        self.steps = []
        counts = {(): 1}
        frontier = ()
        for visit, component in enumerate(self.order):
            active = frontier + (component,)
            slot = {c: j for j, c in enumerate(active)}
            counts = {state + (0,): count for state, count in counts.items()}
            digit_steps = []
            for edge, ends, deltas in registers[visit]:
                increments = tuple(tuple((slot[c], delta[c]) for c in ends)
                                   for delta in deltas)
                digit_steps.append(_DigitStep(edge, increments, counts))
                after = {}
                for state, count in counts.items():
                    for increment in increments:
                        key = _shift(state, increment, 1)
                        after[key] = after.get(key, 0) + count
                counts = after
                self.max_states = max(self.max_states, len(counts))

            keep = tuple(j for j, c in enumerate(active) if last[c] > visit)
            close = tuple(j for j, c in enumerate(active) if last[c] == visit)
            target = tuple(law.target[c] for c in active)
            # Among states that survive, every forgotten coordinate is fixed.
            # Hence projection onto keep is injective.
            counts = {tuple(state[j] for j in keep): count for state, count in counts.items()
                      if all(state[j] == target[j] for j in close)}
            self.steps.append(_ComponentStep(digit_steps, keep, target))
            frontier = tuple(active[j] for j in keep)
            self.width = max(self.width, len(frontier))
        self._count = counts.get((), 0)

    def count(self):
        """Number of complete digit words, before independent named padding."""
        return self._count

    def unrank(self, index):
        """Return one complete register-to-digit map for each integer index."""
        index = integer_index(index)
        if not 0 <= index < self._count:
            raise IndexError("index outside the solution fiber")
        state = ()
        digits = {}
        for step in reversed(self.steps):
            expanded = list(step.target)
            for slot, value in zip(step.keep, state, strict=True):
                expanded[slot] = value
            state = tuple(expanded)
            for digit_step in reversed(step.digits):
                for digit, increment in enumerate(digit_step.increments):
                    previous = _shift(state, increment, -1)
                    count = digit_step.before.get(previous, 0)
                    if index < count:
                        digits[digit_step.edge] = digit
                        state = previous
                        break
                    index -= count
            # This visit introduced its component with residue zero.
            assert state[-1] == 0
            state = state[:-1]
        return self.law._finish(digits, self.law.order, self.law.pivot)

    def draw_digits(self, rng=None):
        if not self._count:
            raise ValueError("no satisfying register word")
        rng = SystemRandom() if rng is None else rng
        return self.unrank(rng.randrange(self._count))

    def draw(self, rng=None):
        """Return a uniform named witness, including the packet helpers and padding."""
        rng = SystemRandom() if rng is None else rng
        digits = self.draw_digits(rng)
        return self.law.named_word(digits, rng.getrandbits(len(self.law.padding)))
