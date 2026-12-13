"""Two fields divide each rigid group in orthogonal directions."""
from mixed_charge_rows_with_both_projection_obstructions import Mixed
from numbered_charge_projections_from_graph_tensions import Tension


class Quarters(Mixed):
    def __init__(self, pairs, sign, seed):
        assert pairs >= 1
        Tension.__init__(self, tuple((i, i+1) for i in range(1+2*pairs)), False,
                         sign, seed)
        self.start = self.last+1
        self.packets = []
        for q in (3, 5):
            total = [self.mask[j] for j in self.pools[0]]+[1, self.last]
            for i in range(pairs):
                direction = []
                for j in range(2):
                    mult = 2 if q == 5 and j == 1 else 1
                    pool = self.pools[2*i+1+j]
                    seq = [self.mask[k] for k in pool]
                    total.extend(seq*mult)
                    half = seq[:60] if q == 3 else seq[:30]+seq[60:90]
                    direction.extend(half*mult)
                self.add(q, direction)
            self.add(q, total)
        self.header.extend((-3, 4, -j) for j in range(self.last+1, self.start))
        if len(self.header) % 2:
            self.header.append(self.header[0])

    def separate(self, trial, q):
        x = [0]*self.n
        for j, pool in enumerate(self.pools):
            if j:
                take = [g for i, g in enumerate(pool) if i % 30 < 15]
            else:
                take = pool[:60+((-self.sign-trial)%q)]
            for g in take:
                x[g] = 1
        self.controls(trial, x, field_only=q)
        return x
