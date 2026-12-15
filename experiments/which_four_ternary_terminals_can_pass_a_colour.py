"""Four terminal supports of small connected, positive, centred charts.

Index n internal cells by their outgoing slots. a[0:2*n] are the incoming
occurrences at those cells. a[2*n:] mark terminal outputs. The last two
source IDs 2*n and 2*n+1 mark external inputs.
"""
from collections import Counter
from itertools import combinations_with_replacement, permutations

import finding_a_cover_by_one_ternary_equation_per_square as sq
from switches_for_a_late_third_colour_in_the_signed_clauses import (
    WHEEL, cell, positive_table, rim_ports,
)

LINES = [(1, 2, 0, 0), (0, 0, 1, 2), (1, 2, 1, 2), (1, 2, 2, 1)]
DUAL = {0: 15, 1: 2, 2: 1, 4: 4, 8: 8, 15: 0}


class Patch:
    def __init__(self, a):
        assert sorted(a) == list(range(len(a))) and max(a[-2:]) < len(a)-2
        self.n = n = len(a)//2-1
        self.ports = rim_ports(a)
        self.rim = (2*n, 2*n+1, *a[-2:])
        self.base, self.options = [], []
        for P in self.ports:
            i, j, k, l = [sq.L(e+1) for e in P]
            self.base.append(sq.total(i, j, k[::-1], l[::-1]))
            self.options.extend([sq.plus(i, j[::-1]), sq.plus(k, l[::-1])])

    def pin(self, i, x):
        return sq.plus(sq.L(self.rim[i]+1), sq.L(0, -x))

    def image(self, mask):
        rows = self.base+[self.options[2*i+((mask>>i)&1)] for i in range(self.n)]
        lifts = {}
        for j, vals in enumerate(LINES):
            x = sq.solution(rows + [self.pin(i, v) for i, v in enumerate(vals)])
            if x is not None:
                D = [sq.value(sq.L(e+1), x) for e in range(2*self.n+2)]
                assert tuple(D[e] for e in self.rim) == vals
                assert all(cell(*(D[e] for e in P)) for P in self.ports)
                lifts[1<<j] = D
        return lifts

    def recover(self):
        # Polynomial on a given connected open patch of arbitrary size.
        lifts = {}
        for i in (2, 3):
            rows = self.base + [self.pin(0, 0), self.pin(i, 1)]
            selected, _ = sq.choose(rows, self.options)
            assert len(selected) == self.n
            assert sq.solution(rows + [self.options[k] for k in selected]) is not None
            mask = sum(1 << (k//2) for k in selected if k % 2)
            for S in (mask, mask ^ ((1<<self.n)-1)):
                lifts.update(self.image(S))
        assert sum(lifts) in (3, 7, 11, 12, 15)
        return lifts

    def full(self):
        masks, total = [], 0
        for mask in range(1<<self.n):
            r = sum(self.image(mask))
            masks.append(r)
            total |= r
        assert [DUAL[r] for r in masks] == masks[::-1]
        assert total in (3, 7, 11, 12, 15)
        assert not (sum(self.recover()) & ~total)
        return total


def representatives(n):
    # Exhaust unlabeled directed internal multigraphs with two missing ports
    # on each side. Allow loops and repeated arcs. Input/output orders may
    # interchange the two diagonal lines but cannot change the switch test.
    seen = set()
    for edges in combinations_with_replacement(range(n*n), 2*n-2):
        arcs = [divmod(e, n) for e in edges]
        if any(max(Counter(e[k] for e in arcs).values(), default=0)>2 for k in (0, 1)):
            continue
        hit = {0}
        for _ in range(n):
            hit |= {v for a, b in arcs if a in hit or b in hit for v in (a, b)}
        if len(hit) != n:
            continue
        key = min(tuple(sorted(n*p[i]+p[j] for i, j in arcs))
                  for p in permutations(range(n)))
        if key in seen:
            continue
        seen.add(key)
        take = [0]*n
        slots = [[] for _ in range(n)]
        for u, v in arcs:
            slots[v].append(2*u+take[u])
            take[u] += 1
        a = []
        free = iter((2*n, 2*n+1))
        for s in slots:
            a.extend(s+[next(free) for _ in range(2-len(s))])
        yield a+sorted(set(range(2*n))-set(a))


def main():
    for n in range(1, 5):
        h = Counter(Patch(a).full() for a in representatives(n))
        assert h[12] == 0
        print(n, sorted(h.items()))
    examples = [(3, [2, 3, 0, 1]), (7, [5, 3, 1, 4, 0, 2]),
                (11, [5, 3, 1, 4, 2, 0]), (15, [4, 5, 1, 0, 3, 2]),
                (12, WHEEL)]
    for mask, a in examples:
        p = Patch(a)
        assert p.full() == mask
        _, direct = positive_table(p.ports)
        assert len(direct) == 3+6*mask.bit_count()
        print(mask, len(direct), sum(p.recover()))


if __name__ == "__main__":
    main()
