"""Explicit shifts for arbitrary mixed columns and additional split rigid pools."""
from itertools import product

from centered_integer_from_arbitrary_projected_charge_rows import center
from numbered_charge_projections_from_graph_tensions import Tension


def projective(q):
    return tuple((1, j) for j in range(q))+((0, 1),)


def fixture(grid):
    base = [((1, 0), (1, 0)), ((1, 0), (2, 0))]
    return base + (list(product(projective(3), projective(5))) if grid else [])


class Mixed(Tension):
    def __init__(self, columns, rigid, sign, seed):
        """One pair of coefficient columns per unsplit cluster.

        Each new split pool gets a separate row at three. Its whole count
        enters the first equation at five and its first half has a unit row.
        """
        assert columns and rigid >= 0
        for j, q in enumerate((3, 5)):
            assert 1 <= len(columns[0][j]) and any(x % q for x in columns[0][j])
            assert all(len(pair[j]) == len(columns[0][j]) for pair in columns)
        assert all(any(c % q for col, q in zip(pair, (3, 5)) for c in col)
                   for pair in columns)
        # Reuse only the original header, placement and random sign convention.
        size = len(columns)+rigid
        super().__init__(tuple((i, i+1) for i in range(size)), False, sign, seed)
        self.start = self.last+1
        self.packets = []
        self.base = len(columns)
        self.rigid = rigid
        seqs = [[self.mask[j] for j in pool] for pool in self.pools]
        seqs[0].extend((1, self.last))
        for j, q in enumerate((3, 5)):
            for h in range(len(columns[0][j])):
                seq = []
                for i, col in enumerate(columns):
                    c = center(col[j][h], q)
                    assert len(seqs[i]) % q == 0
                    seq.extend((seqs[i] if c > 0 else [-v for v in seqs[i]])*abs(c))
                if q == 5 and not h:
                    for i in range(self.base, size):
                        seq.extend(seqs[i])
                self.add(q, seq)
        for i in range(self.base, size):
            self.add(3, seqs[i])
            self.add(5, seqs[i][:60])
        self.header.extend((-3, 4, -j) for j in range(self.last+1, self.start))
        if len(self.header) % 2:
            self.header.append(self.header[0])

    def add(self, q, seq):
        left = []
        for k in range(0, len(seq), 40):
            link = []
            if k+40 < len(seq):
                link = list(range(self.start, self.start+q))
                self.start += q
            row = left+seq[k:k+40]+link
            assert 2 <= len(row) <= 50
            self.packets.append((q, row, link))
            left = [-i for i in link]

    def witness(self, trial, q):
        """Separate-field assignments with all control signs available."""
        x = [0]*self.n
        for i, pool in enumerate(self.pools):
            if i < self.base:
                places = pool[:60+int(i == 0)*((-self.sign-trial) % q)]
            else:
                places = pool[:30]+pool[60:90]
            for j in places:
                x[j] = 1
        self.controls(trial, x, field_only=q)
        return x
