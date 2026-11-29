"""Protect one genuinely opposed pair per mixed clause and optimize component flips."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb
from random import SystemRandom

from sampling_a_random_clause_forest import implication_components


ODD_CORNERS = (1, 2, 4, 7)
MIXED_CORNERS = (1, 2, 3, 4, 5, 6)


def truth(literal, word):
    return ((word >> (abs(literal)-1)) & 1) ^ (literal < 0)


def opposed_pairs(row, seed):
    return tuple((abs(u), abs(v)) for u, v in combinations(row, 2) if truth(u, seed) != truth(v, seed))


def choose_pairs(rows, seed, rng=None):
    rng = SystemRandom() if rng is None else rng
    return tuple(rng.choice(options) if options else None for options in
                 (opposed_pairs(row, seed) for row in rows))


def reach_probability(rows, seed, target):
    """Probability that some flip of the selected components equals this target."""
    weight = Fraction(1)
    for row in rows:
        at_seed = opposed_pairs(row, seed)
        if at_seed:
            common = set(at_seed).intersection(opposed_pairs(row, target))
            weight *= Fraction(len(common), len(at_seed))
            if not weight:
                break
    return weight


class ComponentRepair:
    def __init__(self, rows, seed, pairs):
        rows, pairs = tuple(rows), tuple(pairs)
        if len(rows) != len(pairs) or any(len(row)!=3 or len({abs(v) for v in row})!=3
                                          or 0 in row for row in rows):
            raise ValueError("expected proper ternary clauses and one pair entry per row")
        self.seed = seed
        sites = sorted({abs(v) for row in rows for v in row})
        parent = {v: v for v in sites}

        def root(v):
            while parent[v] != v:
                parent[v] = parent[parent[v]]
                v = parent[v]
            return v

        monochromatic = []
        for row, pair in zip(rows, pairs):
            options = opposed_pairs(row, seed)
            if not options and pair is None:
                monochromatic.append(row)
                continue
            if pair is None or len(pair) != 2 or not any(set(pair) == set(option) for option in options):
                raise ValueError("protect precisely one opposed pair in each initially mixed clause")
            u, v = pair
            parent[root(u)] = root(v)
        numbers = {}
        self.component = {}
        masks = []
        for v in sites:
            r = root(v)
            index = numbers.setdefault(r, len(numbers))
            if index == len(masks):
                masks.append(0)
            self.component[v] = index
            masks[index] |= 1 << (v-1)
        self.masks = tuple(masks)
        self.residual = []
        for row in monochromatic:
            sign = -1 if truth(row[0], seed) else 1
            ids = sorted({self.component[abs(v)]+1 for v in row})
            self.residual.append(tuple(sign*i for i in ids))

    def lift(self, flips):
        word = self.seed
        for j, mask in enumerate(self.masks):
            if flips >> j & 1:
                word ^= mask
        return word

    def minimum(self):
        """Enumerate the residual component bits, retaining multiplicity of repeated constraints."""
        active = sorted({abs(v) for row in self.residual for v in row})
        index = {v: i+1 for i, v in enumerate(active)}
        rows = [tuple(index[abs(v)] if v > 0 else -index[-v] for v in row)
                for row in self.residual]
        best = None
        for assignment in range(1 << len(active)):
            cost = sum(not any(truth(v, assignment) for v in row) for row in rows)
            if best is None or cost < best[0]:
                flips = sum(((assignment >> i) & 1) << (v-1) for i, v in enumerate(active))
                best = cost, self.lift(flips)
        return best

    def binary_witness(self):
        """Find a perfect lift whenever the unit/binary residual is satisfiable."""
        if any(len(row) > 2 for row in self.residual):
            raise ValueError("the residual has a ternary component clause")
        labels = implication_components(len(self.masks), self.residual)
        flips = 0
        for i in range(1, len(self.masks)+1):
            if labels[i] == labels[-i]:
                return None
            flips |= int(labels[i] > labels[-i]) << (i-1)
        return self.lift(flips)


def packet(scope, corners):
    return tuple(tuple(-v if corner >> i & 1 else v for i, v in enumerate(scope))
                 for corner in corners)


def loose_packet_tree(cells, corners):
    return tuple(row for i in range(cells)
                 for row in packet((2*i+1,2*i+2,2*i+3), corners))


def repair_equality_tree(cells, seed, pairs):
    """Orient each loose six-corner packet to repair every currently unlockable triple."""
    problem = ComponentRepair(loose_packet_tree(cells,MIXED_CORNERS), seed, pairs)
    word = seed & 1
    for i in range(cells):
        start = 2*i
        shared = (word >> start) & 1
        sites = range(start+1,start+4)
        if len({problem.component[v] for v in sites}) == 1:
            local = (seed >> start) & 7
            if (local & 1) != shared:
                local ^= 7
        else:
            local = 7*shared
        word |= local << start
    return word


def bridged_parity_packets(cells):
    rows = tuple(row for i in range(cells)
                 for row in packet((3*i+1,3*i+2,3*i+3), ODD_CORNERS))
    return rows + tuple((-(3*i+2), 3*i+4, 3*cells+i+1) for i in range(cells-1))


def bridge_majority_word(cells, seed, pairs):
    """Produce a minimum-loss word for the supplied protected graph on the bridged packets."""
    problem = ComponentRepair(bridged_parity_packets(cells), seed, pairs)
    votes = defaultdict(list)
    for i in range(cells):
        prefer = ((seed >> (3*i)) & 7).bit_count()%2
        votes[problem.component[3*i+1]].append(prefer)
    flips = 0
    for j, bits in votes.items():
        flips |= int(2*sum(bits) > len(bits)) << j
    for i in range(cells-1):
        helper = 3*cells+i+1
        j = problem.component[helper]
        if j not in votes and not truth(helper, seed):
            flips |= 1 << j
    return problem.lift(flips)


def bridge_optimum_weights(cells):
    """Integer cost histogram with total mass 2**cells * 4**(cells-1)."""
    if cells < 1:
        raise ValueError("at least one packet is required")
    clusters = [[]]
    totals = [[]]
    for size in range(1,cells+1):
        local = [0]*(size//2+1)
        for ones in range(size+1):
            local[min(ones,size-ones)] += comb(size,ones)
        clusters.append(local)
        total = local.copy()
        for first in range(1,size):
            for i, count in enumerate(clusters[first]):
                for j, suffixes in enumerate(totals[size-first]):
                    total[i+j] += 3*count*suffixes
        totals.append(total)
    return tuple(totals[cells])
