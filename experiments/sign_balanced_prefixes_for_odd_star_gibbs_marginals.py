"""Build the signed reference and random physical prefix for the all-odd Gibbs test."""

from collections import defaultdict
from dataclasses import dataclass

from networkx.utils import UnionFind

from check_sat_loss_at_five_row_junctions import print_native
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions


@dataclass(frozen=True)
class Slot:
    row: int
    position: int
    pivot: int


def odd_target(rows, pivots):
    """Mismatch of the all-one site coloring at each target-two star."""
    sums = dict.fromkeys(pivots,0)
    for p,a,b in rows:
        sums[abs(p)] += (1 if a > 0 else -1) + (1 if b > 0 else -1)
    if any(v % 2 for v in sums.values()):
        raise ValueError("the all-odd sector needs an even number of exterior slots per star")
    return sum((1^(sums[p]//2 % 2)) << i for i,p in enumerate(pivots))


class QuotaPath:
    def __init__(self, clauses):
        model = SignedFourChecks(clauses)
        self.rows = tuple(model.model.rows)
        self.pivots = model.pivots
        positions = {v:i for i,v in enumerate(self.pivots)}
        sockets = defaultdict(lambda: ([],[]))
        for i,(p,a,b) in enumerate(self.rows):
            for pos,lit in enumerate((a,b),1):
                sockets[abs(lit)][lit<0].append(Slot(i,pos,positions[abs(p)]))
        by_site = []
        groups = UnionFind(range(len(self.pivots)))
        for positive,negative in sockets.values():
            if len(positive) != len(negative):
                raise ValueError("each exterior needs matching positive and negative quotas")
            pairs = list(zip(positive,negative,strict=True))
            for a,b in pairs:
                groups.union(a.pivot,b.pivot)
            by_site.append(pairs)
        self.joins = 0
        for pairs in by_site:
            for j in range(1,len(pairs)):
                a,b = pairs[0]
                c,d = pairs[j]
                if groups[a.pivot] != groups[c.pivot]:
                    # Neither removed edge is a bridge in its Eulerian component.
                    pairs[0],pairs[j] = (a,d),(c,b)
                    groups.union(a.pivot,c.pivot)
                    self.joins += 1

        graph = [[] for _ in self.pivots]
        for pairs in by_site:
            for pair in pairs:
                a,b = pair
                graph[a.pivot].append((b.pivot,pair))
                graph[b.pivot].append((a.pivot,pair))
        self.target = odd_target(self.rows,self.pivots)
        pending = self.target
        self.actions = []
        parents = {}
        for root in range(len(graph)):
            if root in parents:
                continue
            parents[root] = None
            order = [root]
            for v in order:
                for other,pair in graph[v]:
                    if other not in parents:
                        parents[other] = v,pair
                        order.append(other)
            for v in reversed(order[1:]):
                if pending & (1 << v):
                    parent,pair = parents[v]
                    self.actions.append(pair)
                    pending ^= (1 << parent) | (1 << v)
        self.reference = pending

    def prefix(self, index):
        """Prefix zero is the reference, the last prefix is the received formula."""
        if not 0 <= index <= len(self.actions):
            raise ValueError("prefix index is outside the exchange path")
        rows = [list(row) for row in self.rows]
        for a,b in self.actions[index:]:
            rows[a.row][a.position] *= -1
            rows[b.row][b.position] *= -1
        return [tuple(row) for row in rows]


def physical_prefix_trial(printed, mismatch_bit, rng):
    """The supplied marginal reader gets a microscopic print and one old pivot name."""
    rows,decorated,_ = recover_printed_junctions(printed)
    path = QuotaPath(rows)
    i = rng.randrange(len(path.pivots))
    if i >= len(path.actions):
        return 0
    slot = rng.choice(path.actions[i])
    packets = print_native(path.prefix(i),decorated)[2]
    query = [row for packet in packets for row in packet]
    bit = mismatch_bit(query,path.pivots[slot.pivot])
    if bit not in (0,1):
        raise ValueError("the query requests a single all-odd mismatch bit")
    return 2*(1-2*bit)
