"""Realize hard direction-search instances in the ordinary torus print.

All latent signal occurrences are actual signed SAT literals. Long
conservation equations are divided by linking successive small graphs.
"""
from functools import lru_cache
from itertools import product
from random import Random

from check_the_same_integer_on_two_numbered_charge_graphs import necessary
from crossed_charge_graphs_with_separate_token_pools import Cross, bit, module
from numbered_color_consequences_of_cubic_tables import Local, field
from shared_integer_from_numbered_cubic_tables import Space


def generators(edges, partial):
    """Signed integer generators on clusters. Cluster zero carries the mark."""
    m = len(edges)
    for v in sorted({z for e in edges for z in e}):
        yield 3, {i+int(partial): 1 if a == v else -1
                  for i, (a, b) in enumerate(edges) if v in (a, b)}
    if not partial:
        for i in range(m):
            yield 5, {i: 1}
        return
    for i in [0]+list(range(m+1, 2*m+1)):
        yield 3, {i: 1}
    yield 5, {**{i: 1 for i in range(m+1, 2*m+1)}, 0: 2}
    for i in range(1, m+1):
        yield 5, {i: 2, m+i: 1}


@lru_cache(maxsize=None)
def transfer(q, count):
    """Recover every coefficient of the all-fresh template before substitution."""
    p, raw, _ = module(q, count)
    t = necessary(raw+p.rows[:7], 0)
    log = {}
    space = field(Local(t), q, log)
    row, = (r for i, r in space.rows.items() if len(i) == 1)
    assert row == {(2*j-1,): 1 for j in p.source}
    assert log[q][1:4] == (200, count, 0)
    print('sparse packet', q, count, len(raw), log[q], flush=True)
    return len(raw), tuple(row.values())


class Tension(Cross):
    def __init__(self, edges, partial, sign, seed):
        assert edges and all(a < b for a, b in edges) and len(edges) == len(set(edges))
        self.edges, self.partial = edges, partial
        self.count = (2*len(edges)+1 if partial else len(edges))
        self.n = n = 120*self.count+13
        self.sign, self.broken = sign, False
        self.last = n+6
        self.header = [tuple(-(i+3) if b else i+3 for i, b in enumerate(pattern))
                       for pattern in product(range(2), repeat=3) if any(pattern)]
        self.header.extend([(-1, 2, 3), (1, -2, 3),
                            (self.last if sign else -self.last, 3, 4)])
        rng = Random(seed)
        self.mask = [(i+6)*rng.choice((-1, 1)) for i in range(n)]
        order = rng.sample(range(n), n)
        self.pools = [tuple(order[:133])]+[tuple(order[j:j+120]) for j in range(133, n, 120)]
        self.swaps = [rng.randrange(2) for _ in self.pools]
        self.ids = tuple(range(11, 2*self.last-1, 2))
        self.start = self.last+1
        self.packets = []
        for q, row in generators(edges, partial):
            literals = []
            for i, a in row.items():
                block = [self.mask[j] for j in self.pools[i]]
                if not i:
                    block.extend((1, self.last))
                assert len(block) % q == 0
                literals.extend(([v if a > 0 else -v for v in block])*abs(a))
            back = []
            for pos in range(0, len(literals), 40):
                new = []
                if pos+40 < len(literals):
                    new = list(range(self.start, self.start+q))
                    self.start += q
                seq = back+literals[pos:pos+40]+new
                assert 2 <= len(seq) <= 50
                self.packets.append((q, seq, new))
                back = [-j for j in new]

    def modules(self):
        start = self.start
        for q, seq, _ in self.packets:
            p, raw, private = module(q, len(seq))
            names = dict(zip(p.source, seq, strict=True))
            names[3] = 3
            names.update((a, j+start) for j, a in enumerate(private))
            start += len(private)
            yield q, p, raw, names, private, start

    def honest(self):
        x = [0]*self.n
        for i, group in enumerate(self.pools):
            for j in group[:60+13*self.sign*int(i == 0)]:
                x[j] = 1
        return tuple(x)

    def controls(self, mark, x, dummy=0, field_only=None):
        ctrl = super().controls(mark, x, dummy)
        for q, seq, new in self.packets:
            if new:
                adjust = -sum(bit(ctrl, j) for j in seq[:-q]) % q
                ctrl.update({j: int(i < adjust) for i, j in enumerate(new)})
            if field_only is None or q == field_only:
                assert sum(bit(ctrl, j) for j in seq) % q == 0
        return ctrl

    def numbered(self, trial, stats):
        """Apply the signed literal substitution to each verified packet law."""
        p = {q: Space(q, retain=self.ids) for q in (3, 5)}
        amount = 0
        for q, seq, _ in self.packets:
            count, column = transfer(q, len(seq))
            amount += count
            row = {(): 0}
            for u, c in zip(seq, column, strict=True):
                j = abs(u)
                if j in (1, self.last):
                    row[()] += c*((trial if j == 1 else self.sign) ^ int(u < 0))
                else:
                    idx = (2*j-1,)
                    row[idx] = row.get(idx, 0)+c*(1 if u > 0 else -1)
                    row[()] += c*int(u < 0)
            p[q].add(row)
        stats['modular clauses'] = amount
        return {q: space.on(self.ids) for q, space in p.items()}
