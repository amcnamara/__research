"""Order-five half-counts and independent quartets on each parity of the label order.

The enormous free suffix is homogeneous. Encode it by its actual index map.
"""
from dataclasses import dataclass
from itertools import combinations

from numbered_charge_projections_from_graph_tensions import Tension


class Split(Tension):
    def __init__(self, edges, sign, seed):
        super().__init__(edges, False, sign, seed)
        self.packets = [(q, seq, new) for q, seq, new in self.packets if q == 3]
        self.start = self.last+1+sum(len(link) for _, _, link in self.packets)
        self.halves = []
        for i, group in enumerate(self.pools):
            for h, half in enumerate((group[:60], group[60:])):
                seq = [self.mask[j] for j in half]
                if not i and h:
                    seq.extend((1, self.last))
                assert len(seq) in (60, 75)
                link = list(range(self.start, self.start+5))
                self.start += 5
                self.packets.append((5, seq[:40]+link, link))
                self.packets.append((5, [-i for i in link]+seq[40:], []))
                self.halves.append(half)
        # Give each signal connecting packets a second label in each polarity.
        self.header.extend((-3, 4, -j) for j in range(self.last+1, self.start))
        if len(self.header) % 2:
            self.header.append(self.header[0])

    def common(self, q, trial):
        """One balanced placement suitable for either separate field."""
        x = []
        w = (-self.sign-trial) % q
        for h, half in enumerate(self.halves):
            x.extend(half[:30+w*int(h == 1)])
        z = tuple(int(i in set(x)) for i in range(self.n))
        self.controls(trial, z, field_only=q)
        return z


@dataclass(frozen=True)
class Layout:
    old: int

    def __post_init__(self):
        assert self.old >= 2 and not self.old % 2
        assert self.h >= self.degree and 2**self.h > self.q//64+1

    @property
    def h(self):
        return 64+2*self.old.bit_length()

    @property
    def new(self):
        return 3*self.old+2*self.h

    @property
    def labels(self):
        return self.old+23*self.new

    @property
    def degree(self):
        return ((64*self.labels-1).bit_length()+1)//2*2

    @property
    def q(self):
        return 1 << self.degree

    def place(self, j):
        """True location of old label j after all insertions."""
        assert 0 <= j < self.old
        return j+48*(j//2)+8*self.h*int(j >= 2)

    def start(self, i):
        """First of eight consecutive live labels on the ith free variable."""
        assert 0 <= i < self.new
        before = min(self.old//2, 1+max(0, i-self.h)//6)
        return 8*i+2*before

    def sequence(self):
        """Generate the two identical stride shapes for a small model."""
        for i in range(self.old//2):
            yield ('old', i)
            n = 6+self.h*(int(i == 0)+int(i+1 == self.old//2))
            for k in range(n):
                for _ in range(4):
                    yield ('quartet', (i, k))

    def total_cost(self, variables, clauses, length):
        """Extend each old literal word by setting every dummy to zero."""
        assert length == self.old and 2*variables+7*clauses == length
        # For each pair a < b of 3,4,5 use clause (-a, b, -j).
        # Only the two records (0, 0, 0), (0, 0, 1) are live there.
        v, c = variables+self.new, clauses+3*self.new
        assert 2*v+7*c == self.labels
        return v, c, self.labels


def complete_graph(n):
    return tuple(combinations(range(n), 2))
