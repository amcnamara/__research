"""Lift a received native host decomposition to connected affine phases while keeping every measurement."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product

import networkx as nx

from canceling_unobserved_star_components_in_activity_polynomials import indices
from check_direction_basis_choices_on_original_planar_sat_words import respects
from coupled_lane_choices_on_measured_planar_sat_words import _star_terms, component_moves
from exact_cover_at_the_native_cutoff_of_measured_sat_lanes import diamond_order
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from minimizing_planar_fano_bands import Factor, eliminate, layered_bags
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


def frontier_bags(graph, sequence):
    pending = set(graph)
    boundary = set()
    path = nx.Graph()
    previous = None
    for v in sequence:
        bag = frozenset(boundary | {v})
        path.add_node(bag)
        if previous is not None and previous != bag:
            path.add_edge(previous,bag)
        previous = bag
        pending.remove(v)
        boundary = {a for a in bag if pending.intersection(graph[a])}
    return path


def balanced_host_bags(graph, separator_size):
    """Search for balanced separators of a fixed size and retain all ancestors in each bag."""
    if separator_size<1:
        raise ValueError("the separator size must be positive")
    bags = nx.Graph()
    stack = [(frozenset(graph),None)]
    while stack:
        remaining,parent = stack.pop()
        if len(remaining)<=separator_size:
            cut,parts = remaining,[]
        else:
            cut = None
            for size in range(1,separator_size+1):
                for candidate in combinations(sorted(remaining),size):
                    pieces = list(nx.connected_components(graph.subgraph(remaining.difference(candidate))))
                    if all(2*len(p)<=len(remaining) for p in pieces):
                        cut,parts = frozenset(candidate),pieces
                        break
                if cut is not None:
                    break
            if cut is None:
                return None
        bag = cut if parent is None else parent|cut
        bags.add_node(bag)
        if parent is not None:
            bags.add_edge(parent,bag)
        stack.extend((frozenset(part),bag) for part in parts)
    return bags


def host_decomposition(graph):
    _, tree = nx.approximation.treewidth_min_fill_in(graph)
    try:
        sequence = diamond_order(graph)
    except (ValueError,KeyError):
        pass
    else:
        tree = min((tree,frontier_bags(graph,sequence)),key=lambda t:max(map(len,t)))
    size = max(map(len,tree))
    levels = len(graph).bit_length()
    # At host width w every induced subgraph has a balanced separator of size <=w+1.
    # Thus either returned tree has O((w+1) log n) entries per bag without advice.
    cap = 1
    while cap*levels<size:
        found = balanced_host_bags(graph,cap)
        if found is not None:
            return found
        cap += 1
    return tree


def checked_bags(graph, tree):
    if not len(tree) or not nx.is_tree(tree) or set().union(*tree) != set(graph):
        raise ValueError("the supplied host bags must form a tree covering the free sites")
    for v in graph:
        contains = [bag for bag in tree if v in bag]
        if not nx.is_connected(tree.subgraph(contains)):
            raise ValueError("a host vertex has disconnected bags")
        if not set(graph[v]) <= set().union(*contains):
            raise ValueError("a host edge has no containing bag")
    return list(nx.bfs_tree(tree,next(iter(tree))))


def reduced_factor(variables, values, weight):
    active = [j for j in range(len(variables))
              if any(values[m] != values[m^(1<<j)] for m in range(len(values)) if not (m>>j)&1)]
    sites = tuple(variables[j] for j in active)
    costs = {}
    for bits in product((0,1),repeat=len(active)):
        mask = sum(b << j for b,j in zip(bits,active))
        costs[bits] = weight*values[mask]
    return Factor(sites,costs)


def lifted_order(bags, phases_at, active):
    highest = {}
    max_bag = 0
    for bag in bags:
        present = {i for v in bag for i in phases_at[v] if i in active}
        max_bag = max(max_bag,len(present))
        for i in sorted(present):
            highest.setdefault(i,True)
    if set(highest) != active:
        raise ValueError("one measured phase is outside the host bags")
    return list(reversed(highest)),max_bag


class ConnectedMeasuredPhases:
    def __init__(self, printed, pins, observations, *, max_arity=60):
        self.pins = dict(pins)
        self.observations = tuple(observations)
        self.reader = NumberedCyclicSAT(printed)
        self.repair = repair = MeasuredNativeRepair(self.reader,self.pins,self.observations)
        self.base = repair.repair().word
        self.moves, full = component_moves(repair)
        if not full:
            raise ValueError("the disjoint measured moves must span the entire observed fiber")
        self.host = nx.Graph()
        self.host.add_nodes_from(repair.reference.pivots)
        for kind, groups, _, _ in repair.prices.tables:
            if kind==0:
                self.host.add_edge(*groups)
        site_owner = repair.prices.site_group
        self.footprints = []
        self.phases_at = defaultdict(set)
        phase = {}
        for i,move in enumerate(self.moves):
            sites = tuple(indices(move))
            footprint = frozenset(site_owner[site] for site in sites)
            if not footprint or not nx.is_connected(self.host.subgraph(footprint)):
                raise ValueError("an observed phase has a disconnected free-bundle footprint")
            self.footprints.append(footprint)
            for v in footprint:
                self.phases_at[v].add(i)
            for site in sites:
                phase[site] = i
        self.constant = 0
        self.factors = []
        for _,_,ends,weight in repair.prices.tables:
            variables,values = _star_terms(ends,self.base,phase,max_arity)
            factor = reduced_factor(variables,values,weight)
            if factor.sites:
                self.factors.append(factor)
            else:
                self.constant += factor.costs[()]

    def exterior(self, choices):
        word = self.base
        for i,bit in choices.items():
            if bit:
                word ^= self.moves[i]
        return word

    def _finish(self, choices, lower, omitted, peak, report):
        cost,named = self.reader.native.complete(self.exterior(choices))
        literal_price = self.constant + sum(f.value(choices) for f in self.factors)
        if cost != literal_price or not lower <= cost <= lower+omitted:
            raise ArithmeticError("the measured phase backtrace disagrees with its original native price")
        if not respects(named,self.observations) or any(named[v]!=b for v,b in self.pins.items()):
            raise ArithmeticError("the returned original word violates a physical observation")
        report.update(lower=lower,omitted=omitted,peak=peak,cost=cost)
        return named,report

    def exact(self, tree=None, *, bag_budget=None):
        tree = host_decomposition(self.host) if tree is None else tree
        bags = checked_bags(self.host,tree)
        active = set().union(*(set(f.sites) for f in self.factors))
        order,max_bag = lifted_order(bags,self.phases_at,active)
        if bag_budget is not None and max_bag > bag_budget:
            raise ValueError("the verified phase bag exceeds the supplied exact-solve budget")
        val,bits,peak = eliminate(self.factors,order)
        choices = dict.fromkeys(range(len(self.moves)),0)
        choices.update(bits)
        assert peak<=max_bag<=30*max(map(len,bags))
        return self._finish(choices,self.constant+val,0,peak,
                            dict(host_width=max(map(len,bags))-1,lifted_bag=max_bag))

    def bands(self, period, root=None):
        if not isinstance(period,int) or period<1:
            raise ValueError("the measured band period must be positive")
        if root is None:
            root = min(self.host)
        depth,bags,traversal = layered_bags(self.host,root)
        ordered = [bags[i] for i in traversal]
        lo = [min(depth[v] for v in footprint) for footprint in self.footprints]
        hi = [max(depth[v] for v in footprint) for footprint in self.footprints]
        intervals = [(min(lo[i] for i in f.sites),max(hi[i] for i in f.sites)) for f in self.factors]
        ranges = [f.oscillation() for f in self.factors]
        def touches(a,b,r):
            return a+(r-a)%period<=b
        residues = range(min(period,max(depth.values())+2))
        r = min(residues,key=lambda offset:sum(w for w,(a,b) in zip(ranges,intervals) if touches(a,b,offset)))
        retained = defaultdict(list)
        lower, omitted = self.constant,0
        for f,(a,b),w in zip(self.factors,intervals,ranges):
            if touches(a,b,r):
                lower += min(f.costs.values())
                omitted += w
            else:
                retained[(a-r-1)//period].append(f)
        choices = {}
        peak = max_bag = 0
        for group in retained.values():
            active = set().union(*(set(f.sites) for f in group))
            if active.intersection(choices):
                raise ArithmeticError("retained strips share a measured phase")
            order,cap = lifted_order(ordered,self.phases_at,active)
            val,bits,local_peak = eliminate(group,order)
            assert local_peak<=cap<=90*(period-1)
            lower += val
            peak = max(peak,local_peak)
            max_bag = max(max_bag,cap)
            choices.update(bits)
        for i in range(len(self.moves)):
            choices.setdefault(i,0)
        average = sum(Fraction(w*min(period,b-a+1),period) for w,(a,b) in zip(ranges,intervals))
        assert omitted <= average
        return self._finish(choices,lower,omitted,peak,
                            dict(root=root,residue=r,period=period,expected_omission=average,
                                 total_range=sum(ranges),lifted_bag=max_bag))
