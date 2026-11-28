"""Print and index the connected signed chain with a physical second-order field."""

import argparse
import json
from bisect import bisect_right
from fractions import Fraction as F

from crossed_control_rows_on_the_xor_path import CONTROLS, PrintedXorRing


class ChainOrder:
    """Six physical parities per orientation, with separated, crossed and singly buffered repeats."""
    def __init__(self, ring, signs, controls=CONTROLS):
        self.signs = tuple(signs)
        self.n = len(self.signs)+1
        self.ring, self.controls = ring, controls
        if (ring.sites != 6*self.n or ring.repeats < max(2, controls) or ring.equalities < 2*ring.work+5
                or any(s not in (0, 1) for s in self.signs)):
            raise ValueError("expected six sites per orientation and enough original repeats and buffers")
        self.pairs = []
        for i, sign in enumerate(self.signs):
            left, right = 6*i+4, (6*(i+1)+2)^sign
            self.pairs.extend(((left, right), (left^1, right^1)))
        self.marks = list(range(0, ring.sites, 6))
        self.pair_blocks = len(self.pairs)*controls**2
        self.blocks = self.pair_blocks+self.n*controls
        self.used = [0]*ring.sites
        for u, v in self.pairs:
            self.used[u] = self.used[v] = controls
        for u in self.marks:
            self.used[u] = 2
        self.prefix = [0]
        for count in self.used:
            self.prefix.append(self.prefix[-1]+controls*(ring.repeats-count))
        self.demand_after = ring.total-3

    def matchings(self):
        first, last = [], []
        for base in self.marks:
            for j in range(0, 6, 2):
                first.append((base+j, base+j+1))
                last.append((base+j+1, base+(j+2)%6))
        return first, last

    def ordinary(self, rank):
        ring, c = self.ring, self.controls
        if rank >= self.prefix[-1]:
            return ring.sites*c*ring.repeats+rank-self.prefix[-1]
        site = bisect_right(self.prefix, rank)-1
        used = self.used[site]
        control, local = divmod(rank-self.prefix[site], ring.repeats-used)
        return (site*c+control)*ring.repeats+used+local

    def original(self, position, *, coupled=True, marked=True):
        """Return the original labeled occurrence, keeping two ordinary buffers between all macros."""
        ring, c = self.ring, self.controls
        if position not in range(ring.total):
            raise IndexError("row position outside this ring")
        if position >= 3*ring.work:
            if position == self.demand_after:
                return ring.total-1
            return self.demand_after if position == ring.total-1 else position
        if position >= 6*self.blocks:
            rank, place = divmod(position-6*self.blocks, 3)
            if place:
                return ring.work+4*self.blocks+2*rank+place-1
            return self.ordinary(rank)
        block, place = divmod(position, 6)
        if block < self.pair_blocks:
            group, within = divmod(block, c*c)
            u, v = self.pairs[group]
            i, j = divmod(within, c)
            left, right = (u*c+i)*ring.repeats+j, (v*c+j)*ring.repeats+i
            step = 1 if coupled else 3
        else:
            group, i = divmod(block-self.pair_blocks, c)
            left = (self.marks[group]*c+i)*ring.repeats
            right = left+1
            step = 2 if marked else 3
        if place == 0:
            return left
        if place == step:
            return right
        return ring.work+4*block+place-1-int(place > step)


def chain_partition(signs, edge_bonus, one_bonus=1):
    """Exact normalized-ratio proxy with positive rational weights per agreement and one bit."""
    score = [F(1), F(one_bonus)]
    for sign in signs:
        score = [one_bonus**v*sum(score[u]*(edge_bonus if u^v == sign else 1) for u in (0, 1))
                 for v in (0, 1)]
    return sum(score)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('signs', help='one 0/1 reward parity per link, for example 10110')
    parser.add_argument('--repeat', type=int, default=200000)
    parser.add_argument('--coupling', type=int, default=190)
    parser.add_argument('--spacer', type=int, default=190)
    parser.add_argument('--row', type=int, action='append', default=[])
    parser.add_argument('--matchings', action='store_true')
    args = parser.parse_args()
    signs = tuple(map(int, args.signs))
    ring = PrintedXorRing(6*(len(signs)+1), args.repeat, args.coupling)
    layout = ChainOrder(ring, signs)
    result = dict(path_sites=ring.sites, private_rows=ring.total, spacer=args.spacer, demand_after=layout.demand_after,
                  rows=[(i, ring.row(layout.original(i))) for i in args.row])
    if args.matchings:
        result['opposed_matchings'] = layout.matchings()
    print(json.dumps(result))


if __name__ == "__main__":
    main()
