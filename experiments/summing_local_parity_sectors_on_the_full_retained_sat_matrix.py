"""Sum affine pins within their measured two-terminal blocks and sample all named high bits."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache

import networkx as nx

from canceling_unobserved_star_components_in_activity_polynomials import fundamental, indices, reduce_row
from cold_parity_prefixes_on_hidden_signed_ladders import weighted_choice
from contracting_private_sat_blocks_with_weak_terminal_couplings import (
    EdgeHeatBath, SignedBlockCurve, fill_named_high_bits, log2_interval,
)
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from full_temperature_marginals_on_signed_diamonds import LOCAL_BITS, edge_key, integer_weights
from synthesizing_pauli_clause_updates import parity
from transporting_one_pinned_sector_of_the_retained_sat_law import image, minimum_degree_coordinates


def marked_scopes(records, multiplicities):
    """Recognize the monochromatic pin masks by their measured retained frequencies."""
    counts = Counter(row for row,_ in records)
    pins = tuple(sorted(row for row,n in counts.items() if n in multiplicities))
    targets = defaultdict(set)
    for row,sign in records:
        if counts[row] in multiplicities:
            targets[row].add(sign)
    if any(len(targets[row]) != 1 for row in pins):
        raise ValueError("a candidate marked scope has conflicting measured targets")
    return pins, sum(next(iter(targets[row])) << j for j,row in enumerate(pins))


class LocalSectorTable:
    def __init__(self, block, terms, pins):
        self.vertices = block.vertices
        self.pins = tuple(sorted(pins))
        self.positions = {j:i for i,j in enumerate(self.pins)}
        counts = Counter((arm, sum(1 << self.positions[j] for j in indices(mark)), sign)
                         for arm, mark, sign in terms)
        self.losses = []
        for z in range(1 << len(self.pins)):
            adjusted = Counter()
            for (arm, mark, sign), count in counts.items():
                adjusted[arm, sign ^ parity(z & mark)] += count
            for bits in LOCAL_BITS:
                self.losses.append(sum(count for (arm,sign),count in adjusted.items()
                                       if (0 if arm is None else bits[arm]) != sign))
        self.support = tuple(sorted(set(self.losses)))
        self.histograms = tuple(Counter(self.losses[j::4]) for j in range(4))

    @lru_cache(maxsize=512)
    def terminal_masses(self, weight):
        values = integer_weights(self.support,weight)
        return tuple(sum(count*values[c] for c,count in h.items()) for h in self.histograms)

    def row_mass(self, terminals, weight, arm, mark, target):
        a,b = self.vertices[:2]
        side = terminals[a]+2*terminals[b]
        local_mask = sum(1 << self.positions[j] for j in indices(mark))
        values = integer_weights(self.support,weight)
        failed = 0
        for state in range(side,len(self.losses),4):
            ordinary = 0 if arm is None else LOCAL_BITS[state % 64][arm]
            if ordinary ^ parity((state >> 6) & local_mask) ^ target:
                failed += values[self.losses[state]]
        return Fraction(failed,self.terminal_masses(weight)[side])

    def fill(self, terminals, weight, rng):
        a,b = self.vertices[:2]
        side = terminals[a]+2*terminals[b]
        states = range(side,len(self.losses),4)
        values = integer_weights(self.support,weight)
        word = states[weighted_choice([values[self.losses[j]] for j in states],rng)]
        private = {v:(word >> j & 1) for j,v in enumerate(self.vertices) if j>=2}
        mark = sum(((word >> (6+j)) & 1) << v for j,v in enumerate(self.pins))
        return private, mark


class LocalSectorCurve:
    def __init__(self, records, site_count, pins, reference, max_local_pins):
        if max_local_pins < 0 or site_count < 0:
            raise ValueError("negative local budget or site count")
        self.records = tuple(records)
        self.pins = tuple(pins)
        self.reference = reference
        self.site_count = site_count
        masks = [row for row,_ in self.records]
        if any(row < 0 or row.bit_length() > site_count for row in (*masks,*self.pins)):
            raise ValueError("a row or pin uses an unavailable site")
        if reference < 0 or reference >> len(pins) or any(bit not in (0,1) for _,bit in self.records):
            raise ValueError("invalid reference or target bits")
        pivots = minimum_degree_coordinates(masks,self.pins)
        if len(pivots) != len(pins):
            raise ValueError("dependent proposed pin scopes")
        self.pivot_bits = tuple(1 << j for j in pivots)
        pivot_mask = sum(self.pivot_bits)
        pin_basis,_ = fundamental([row & pivot_mask for row in pins])
        self.column_basis,_ = fundamental([image(pins,x) for x in self.pivot_bits])

        reduced = []
        self.nonconstant = []
        for row,sign in self.records:
            residual, mark = reduce_row(row & pivot_mask,pin_basis)
            if residual:
                raise ArithmeticError("the selected column minor is singular")
            ordinary = row ^ row_sum(pins,mark)
            target = sign ^ parity(mark & reference)
            reduced.append((ordinary,mark,target))
            if ordinary:
                self.nonconstant.append((ordinary,target))
        base = SignedBlockCurve.from_masks(self.nonconstant)
        self.graph = base.graph
        self.parents = base.parents
        self.by_edge = {}
        terms = defaultdict(list)
        owners = {}
        constant_marks = []
        self.addresses = [None]*len(reduced)
        self.constant_loss = 0
        edge_records = iter(base.records)
        for i,(ordinary,mark,target) in enumerate(reduced):
            if ordinary:
                edge,_ = next(edge_records)
                block,arm = base.lookup[edge]
                terms[block].append((arm,mark,target))
                self.addresses[i] = edge_key(*block.vertices[:2]),arm,mark,target
                for j in indices(mark):
                    if owners.setdefault(j,block) != block:
                        raise ValueError("a named parity reaches more than one terminal block")
            elif mark:
                constant_marks.append((i,mark,target))
            else:
                self.constant_loss += target
                self.addresses[i] = None,None,0,target
        if len(owners) != len(pins):
            raise ValueError("each marked parity must reach a measured block")
        for i,mark,target in constant_marks:
            blocks = {owners[j] for j in indices(mark)}
            if len(blocks) != 1:
                raise ValueError("a constant-mask record couples separate blocks")
            block = blocks.pop()
            terms[block].append((None,mark,target))
            self.addresses[i] = edge_key(*block.vertices[:2]),None,mark,target
        assigned = defaultdict(list)
        for j,block in owners.items():
            assigned[block].append(j)
        for block,entries in terms.items():
            if len(assigned[block]) > max_local_pins:
                raise ValueError("the observed block exceeds the supplied local enumeration budget")
            table = LocalSectorTable(block,entries,assigned[block])
            self.by_edge[edge_key(*table.vertices[:2])] = table

    tables = SignedBlockCurve.tables

    def chain(self, weight):
        return EdgeHeatBath(self,Fraction(weight))

    def draw(self, chain, rng):
        if chain.curve is not self:
            raise ValueError("the terminal chain must be compiled from these local sums")
        terminals, horizon = chain.terminal_draw(rng)
        spins = dict(terminals)
        syndrome = self.reference
        for table in self.by_edge.values():
            local,mark = table.fill(terminals,chain.weight,rng)
            spins.update(local)
            syndrome ^= mark
        word = fill_named_high_bits(self.nonconstant,self.site_count,spins,rng)
        residual, flips = reduce_row(syndrome ^ image(self.pins,word),self.column_basis)
        if residual:
            raise ArithmeticError("unable to lift the local named parities")
        return word ^ row_sum(self.pivot_bits,flips), horizon

    def row_given_terminals(self, index, terminals, weight):
        edge,arm,mark,target = self.addresses[index]
        if edge is None:
            return Fraction(target)
        return self.by_edge[edge].row_mass(terminals,Fraction(weight),arm,mark,target)

    def row_estimate(self, chain, index, rng, error):
        """Fixed-time [0,1] estimate of an included row with the requested mean bias bound."""
        if chain.curve is not self or not 0 <= index < len(self.records):
            raise ValueError("need an included address and this model's terminal chain")
        terminals = chain.bounded_terminals(rng,error)
        return self.row_given_terminals(index,terminals,chain.weight)

    def normalized_edge_factor(self, edge, weight):
        table = self.by_edge[edge]
        a,b,_,_ = table.terminal_masses(weight)
        return Fraction(a+b, (32 << len(table.pins))*weight.denominator**max(table.support))

    def integrated_interval(self, bits=8):
        w = Fraction(1,256)
        lower = upper = -8*self.constant_loss
        forest = nx.utils.UnionFind(self.parents)
        odds = {}
        for edge,(a,b) in self.tables(w).items():
            lo,hi = log2_interval(self.normalized_edge_factor(edge,w),bits)
            lower += lo
            upper += hi
            odds[edge] = Fraction(abs(a-b),a+b)
        for e in sorted(odds,key=odds.get,reverse=True):
            a,b = e
            if forest[a] == forest[b]:
                lower += log2_interval(1-odds[e],bits)[0]
                upper += log2_interval(1+odds[e],bits)[1]
            else:
                forest.union(a,b)
        return -upper/(8*len(self.records)),-lower/(8*len(self.records))
