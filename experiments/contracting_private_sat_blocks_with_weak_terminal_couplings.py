"""Read and sample included thermal parities on a connected graph of signed block transfers."""

from bisect import bisect_left, bisect_right
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod

import networkx as nx

from full_temperature_marginals_on_signed_diamonds import DiamondFactors, edge_key
from canceling_unobserved_star_components_in_activity_polynomials import indices


def fill_named_high_bits(records, site_count, bundle_spins, rng):
    """Uniform preimage of the sampled bundle parities, including retained-isolated sites."""
    columns = {}
    for i,(row,_) in enumerate(records):
        if row < 0 or row.bit_length() > site_count:
            raise ValueError("a retained row lies outside the named sites")
        for v in indices(row):
            columns[v] = columns.get(v,0) | (1 << i)
    groups = {}
    for v,occurrences in columns.items():
        groups[occurrences] = groups.get(occurrences,0) | (1 << v)
    if set(bundle_spins) != set(range(len(groups))):
        raise ValueError("need one sampled parity for every received column group")
    word = rng.getrandbits(site_count)
    for i,(_,mask) in enumerate(sorted(groups.items())):
        if (word & mask).bit_count() % 2 != bundle_spins[i]:
            word ^= mask & -mask
    return word


@lru_cache(maxsize=512)
def log2_interval(value, bits=8):
    """Enclose log2 of a positive rational by adjacent dyadics using integer powers."""
    if value <= 0 or bits < 0:
        raise ValueError("expected a positive rational and nonnegative bit precision")
    n = value.numerator ** (1 << bits)
    d = value.denominator ** (1 << bits)
    k = n.bit_length()-d.bit_length()
    low, high = n << max(0,-k), d << max(0,k)
    if low < high:
        k -= 1
    exact = low == high
    return Fraction(k, 1 << bits), Fraction(k+int(not exact), 1 << bits)


class SignedBlockCurve(DiamondFactors):
    def __init__(self, records):
        super().__init__(records)
        self.graph = nx.Graph()
        self.by_edge = {}
        for block in self.blocks:
            edge = edge_key(*block.vertices[:2])
            if edge in self.by_edge:
                raise ValueError("expected a simple terminal graph")
            self.by_edge[edge] = block
            self.graph.add_edge(*edge)
        if max(dict(self.graph.degree()).values()) > 3:
            raise ValueError("terminal degree must be at most three")

    def tables(self, weight):
        weight = Fraction(weight)
        result = {}
        for edge, block in self.by_edge.items():
            a,b,c,d = block.terminal_masses(weight)
            if not (a == d and b == c and a > 0 and b > 0):
                raise ValueError("expected a positive zero-field transfer on each block")
            result[edge] = (a,b)
        return result

    def integrated_interval(self, bits=8):
        """Return a rigorous interval for -log2 Z(1/256)/(8m) on the full retained input."""
        tables = self.tables(Fraction(1,256))
        lower = upper = 0
        interaction = {}
        for edge, (a,b) in tables.items():
            denom = 32 * 256 ** max(self.by_edge[edge].support)
            lo,hi = log2_interval(Fraction(a+b,denom),bits)
            lower += lo
            upper += hi
            interaction[edge] = Fraction(abs(a-b),a+b)
        forest = nx.utils.UnionFind(self.parents)
        for e in sorted(interaction, key=interaction.get, reverse=True):
            a,b = e
            if forest[a] != forest[b]:
                forest.union(a,b)
            else:
                lower += log2_interval(1-interaction[e],bits)[0]
                upper += log2_interval(1+interaction[e],bits)[1]
        norm = 8*len(self.records)
        return -upper/norm,-lower/norm

    def chain(self, weight):
        return EdgeHeatBath(self, Fraction(weight))


def shared_threshold(cuts, rng):
    """Draw the rank of one fair real among finitely many rational thresholds."""
    prefix = rng.getrandbits(8)
    size = 256
    while True:
        left = bisect_right(cuts, Fraction(prefix,size))
        right = bisect_left(cuts, Fraction(prefix+1,size))
        if left == right:
            return left
        prefix = 2*prefix+rng.getrandbits(1)
        size *= 2


class PairUpdate:
    def __init__(self, edge, graph, tables):
        a,b = self.edge = edge
        self.boundary = tuple(sorted((set(graph[a]) | set(graph[b]))-{a,b}))
        self.reverse = int(tables[edge][1] > tables[edge][0])
        adjacent = [(i, k, tables[edge_key(v,neighbor)])
                    for i,v in enumerate(edge)
                    for k,neighbor in enumerate(self.boundary) if graph.has_edge(v,neighbor)]
        thresholds = []
        for mask in range(1 << len(self.boundary)):
            weights = []
            for first,second in product(range(2),repeat=2):
                spins = first,second ^ self.reverse
                mass = tables[edge][spins[0] ^ spins[1]]
                mass *= prod(pair[spins[i] ^ (mask >> k & 1)] for i,k,pair in adjacent)
                weights.append(mass)
            w00,w01,w10,w11 = weights
            thresholds.append((Fraction(w10+w11,sum(weights)), Fraction(w01,w00+w01),
                               Fraction(w11,w10+w11)))
        self.first = tuple(sorted({t[0] for t in thresholds}))
        self.second = tuple(sorted({v for t in thresholds for v in t[1:]}))
        self.ranks = tuple((bisect_left(self.first,p),bisect_left(self.second,r),bisect_left(self.second,s))
                           for p,r,s in thresholds)
        # All admissible completions of at most four boundary spins. -1 denotes unknown.
        self.masks = {values: tuple(mask for mask in range(len(thresholds))
                                   if all(v == -1 or v == (mask >> j & 1)
                                          for j,v in enumerate(values)))
                      for values in product((-1,0,1),repeat=len(self.boundary))}

    def instruction(self, rng):
        return shared_threshold(self.first,rng), shared_threshold(self.second,rng)

    def update(self, spins, instruction):
        first,second = instruction
        boundary = tuple(spins[v] for v in self.boundary)
        possible = [0,0]
        for mask in self.masks[boundary]:
            r,p,q = self.ranks[mask]
            left = int(first <= r)
            right = int(second <= (q if left else p)) ^ self.reverse
            possible[0] |= 1 << left
            possible[1] |= 1 << right
        for v,mask in zip(self.edge,possible,strict=True):
            spins[v] = (None,0,1,-1)[mask]


class EdgeHeatBath:
    def __init__(self, curve, weight):
        self.curve = curve
        self.weight = weight
        self.tables = curve.tables(weight)
        self.max_influence = max(Fraction(abs(a-b),a+b) for a,b in self.tables.values())
        if self.max_influence > Fraction(1,3):
            raise ValueError("the received terminal tables exceed the one-third influence certificate")
        self.updates = tuple(PairUpdate(edge,curve.graph,self.tables) for edge in self.tables)
        self.min_degree = min(dict(curve.graph.degree()).values())

    def horizon(self, error):
        error = Fraction(error)
        if not 0 < error < 1:
            raise ValueError("choose a probability tolerance strictly between zero and one")
        bound = (len(self.curve.parents)*error.denominator+error.numerator-1)//error.numerator
        return (9*len(self.updates)*bound.bit_length()+self.min_degree-1)//self.min_degree

    def terminal_draw(self, rng, cap=None):
        """Couple from the past. A finite cap returns None if some bit is still unknown."""
        if cap is not None and cap < 1:
            raise ValueError("a finite update limit must be positive")
        history = []
        while True:
            size = max(1,2*len(history))
            if cap is not None:
                size = min(cap,size)
            older = []
            for _ in range(size-len(history)):
                kernel = self.updates[rng.randrange(len(self.updates))]
                older.append((kernel,kernel.instruction(rng)))
            history = older+history
            spins = dict.fromkeys(self.curve.parents,-1)
            for kernel,instruction in history:
                kernel.update(spins,instruction)
            if -1 not in spins.values():
                return spins,len(history)
            if size == cap:
                return None

    def completed_spins(self, terminals, rng):
        spins = dict(terminals)
        for block in self.curve.blocks:
            spins.update(block.sample(terminals,self.weight,rng))
        return spins

    def bounded_terminals(self, rng, error):
        """Worst-case polynomial heat bath using a fixed number of random bits."""
        error = Fraction(error)
        steps = self.horizon(error/2)
        count = len(self.updates)
        needed = 2*steps*(count+48)*error.denominator
        bits = ((needed+error.numerator-1)//error.numerator).bit_length()
        scale = 1 << bits
        spins = dict.fromkeys(self.curve.parents,0)
        for _ in range(steps):
            kernel = self.updates[rng.getrandbits(bits)*count >> bits]
            first = bisect_right(kernel.first,Fraction(rng.getrandbits(bits),scale))
            second = bisect_right(kernel.second,Fraction(rng.getrandbits(bits),scale))
            kernel.update(spins,(first,second))
        return spins

    def row_estimate(self, index, rng, error=Fraction(1,10000)):
        """A bounded estimator with the requested absolute error in its mean."""
        sites = self.bounded_terminals(rng,error)
        edge,sign = self.curve.records[index]
        block,j = self.curve.lookup[edge]
        a,b = block.vertices[:2]
        state = sites[a]+2*sites[b]
        return block.failed(j,sign,self.weight,tuple(int(i==state) for i in range(4)))

    def numerical_row(self, index, rng, error):
        """Return a probability with expected absolute numerical error at most error."""
        error = Fraction(error)
        if not 0 < error < 1:
            raise ValueError("choose a probability tolerance strictly between zero and one")
        draws = (error.denominator**2 + error.numerator**2-1)//error.numerator**2
        return sum(self.row_estimate(index,rng,error/2) for _ in range(draws))/draws
