"""Exact ground-chart contraction and positive-temperature sampling on received planar SAT rows."""

from collections import Counter
from functools import cached_property
from itertools import combinations

import networkx as nx

from few_field_draws_from_numbered_ornamented_sat_stars import (
    FewFieldReference, NumberedFewFieldSAT, OrdinarySpinLaw,
)


def plane_edge_classes(host, count):
    """Demaine–Hajiaghayi–Mohar's paired face levels on the simple skeleton."""
    graph = nx.Graph(host)
    edges = sorted(tuple(sorted(edge)) for edge in graph.edges())
    if len(edges) < count:
        return ((),)
    if len(edges) == count:
        # Every single-edge quotient already has width at most count.
        return tuple((edge,) for edge in edges)
    planar, embedding = nx.check_planarity(graph)
    if not planar:
        raise ValueError("a plane contraction partition requires a planar skeleton")
    incidence = nx.Graph()
    seen = set()
    face = 0
    for u in sorted(graph):
        for v in embedding.neighbors_cw_order(u):
            if (u,v) in seen:
                continue
            walk = embedding.traverse_face(u,v,seen)
            for a,b in zip(walk,walk[1:]+walk[:1],strict=True):
                incidence.add_edge(("f",face),("v",a))
                incidence.add_edge(("f",face),("e",min(a,b),max(a,b)))
            face += 1
    lengths = nx.single_source_shortest_path_length(incidence,("v",min(graph)))
    groups = [[] for _ in range(count)]
    for edge in edges:
        level = lengths[("e",*edge)]//2
        groups[((level-1)//2)%count].append(edge)
    # An empty class covers the whole space and certifies its width.
    return ((),) if any(not group for group in groups) else tuple(map(tuple,groups))


def balanced_mark_separator(graph, marks, width):
    """Find a balanced separation on O(width) terminal vertices by integral mincuts."""
    limit = 2*len(marks)//3
    capacity = width+2
    for cut_size in range(width+2):
        for removed in combinations(marks,cut_size):
            remaining = sorted(set(marks)-set(removed))
            network = nx.DiGraph()
            for v in graph:
                if v not in removed:
                    cost = capacity if v in remaining else 1
                    network.add_edge((v,0),(v,1),capacity=cost)
            for u,v in graph.edges():
                if u not in removed and v not in removed:
                    network.add_edge((u,1),(v,0),capacity=capacity)
                    network.add_edge((v,1),(u,0),capacity=capacity)
            # Adjacent surviving markers must belong to the same side.
            blocks = tuple(nx.connected_components(graph.subgraph(remaining)))
            for size in range(len(blocks)+1):
                for chosen in combinations(blocks,size):
                    left = set().union(*chosen)
                    right = set(remaining)-left
                    if len(left)>len(right) or len(right)>limit:
                        continue
                    if not left:
                        return set(removed)
                    flow = network.copy()
                    flow.add_edges_from((("source",(v,0),{"capacity":capacity}) for v in left))
                    flow.add_edges_from((((v,1),"sink",{"capacity":capacity}) for v in right))
                    value,(near,far) = nx.minimum_cut(flow,"source","sink")
                    if value + cut_size <= width+1:
                        return set(removed)|{v for v in graph if (v,0) in near and (v,1) in far}
    raise ValueError("no balanced marker separation at the promised width")


def separator_order(graph,width):
    """Build bounded bags directly; every child contains its entire attachment boundary."""
    mark_count = 3*(width+2)
    result = []
    stack = [(graph,set(),None)]
    while stack:
        current,boundary,emit = stack.pop()
        if emit is not None:
            result.extend(sorted(emit))
            continue
        if len(current) <= mark_count:
            result.extend(sorted(set(current)-boundary))
            continue
        marks = sorted(boundary)+sorted(set(current)-boundary)[:mark_count-len(boundary)]
        separator = balanced_mark_separator(current,marks,width)
        bag = set(marks)|separator
        stack.append((None,None,bag-boundary))
        for part in nx.connected_components(current.subgraph(set(current)-bag)):
            attach = {w for v in part for w in current[v] if w in bag}
            if len(attach) >= mark_count:
                raise ArithmeticError("a child boundary did not shrink below the marker budget")
            stack.append((current.subgraph(part|attach).copy(),attach,None))
    return result


def fill_order(graph, order=None):
    """Return the actual elimination order and its witnessed width."""
    work = graph.copy()
    chosen = []
    width = 0
    for i in range(len(graph)):
        v = min(work,key=lambda x:(work.degree(x),x)) if order is None else order[i]
        neighbors = tuple(work[v])
        width = max(width,len(neighbors))
        work.add_edges_from(combinations(neighbors,2))
        work.remove_node(v)
        chosen.append(v)
    return chosen,width


def quotient_labels(n, edges):
    groups = nx.utils.UnionFind(range(n))
    for u,v in edges:
        groups.union(u,v)
    parts = sorted((sorted(part) for part in groups.to_sets()),key=lambda part:part[0])
    address = {v:i for i,part in enumerate(parts) for v in part}
    return tuple(address[v] for v in range(n))


def packed_bits(value, positions):
    return sum(((value >> p)&1) << i for i,p in enumerate(positions))


class GroundChart:
    """Variable elimination over minimum energies and exact attaining counts."""
    def __init__(self, law, labels, width, *, phase_pins=None):
        self.labels = labels
        self.shore = law.shore
        self.fixed = sum(bit<<v for v,bit in (phase_pins or {}).items())
        graph = nx.Graph()
        graph.add_nodes_from(labels)
        factors = []
        for v,label in enumerate(labels):
            sign = (law.shore >> v)&1
            price = -1-4*((law.field >> v)&1)
            factors.append(((label,),((price*sign,1),(price*(1-sign),1))))
        for (u,v),local in zip(law.ends,law.local,strict=True):
            a,b = labels[u],labels[v]
            scope = tuple(sorted({a,b}))
            iu,iv = scope.index(a),scope.index(b)
            if a != b:
                graph.add_edge(a,b)
            table = []
            for assignment in range(1 << len(scope)):
                s = ((law.shore >> u)^(assignment >> iu))&1
                t = ((law.shore >> v)^(assignment >> iv))&1
                table.append(local[2*s+t])
            factors.append((scope,table))
        if phase_pins:
            graph.remove_nodes_from(phase_pins)
            conditioned = []
            for scope,table in factors:
                remaining = tuple(u for u in scope if u not in phase_pins)
                if len(remaining)==len(scope):
                    conditioned.append((scope,table))
                    continue
                fixed = sum(phase_pins.get(u,0)<<i for i,u in enumerate(scope))
                positions = [i for i,u in enumerate(scope) if u not in phase_pins]
                values = []
                for word in range(1<<len(remaining)):
                    index = fixed + sum(((word>>j)&1)<<i for j,i in enumerate(positions))
                    values.append(table[index])
                conditioned.append((remaining,values))
            factors = conditioned
        order,self.width = fill_order(graph)
        if self.width > width:
            order,self.width = fill_order(graph,separator_order(graph,width))
            if self.width > 4*width+7:
                raise ArithmeticError("invalid separator elimination certificate")
        self.steps = []
        for v in order:
            touched = [(scope,table) for scope,table in factors if v in scope]
            factors = [(scope,table) for scope,table in factors if v not in scope]
            neighbors = tuple(sorted({u for scope,_ in touched for u in scope if u!=v}))
            ports = (v,*neighbors)
            tables = [(tuple(ports.index(u) for u in scope),table) for scope,table in touched]
            reduced,choices = [],[]
            for pins in range(1 << len(neighbors)):
                totals = []
                for value in (0,1):
                    word = 2*pins+value
                    energy,ways = 0,1
                    for positions,table in tables:
                        cost,count = table[packed_bits(word,positions)]
                        energy += cost
                        ways *= count
                    totals.append((energy,ways))
                best = min(cost for cost,_ in totals)
                weights = tuple(ways if cost==best else 0 for cost,ways in totals)
                choices.append(weights)
                reduced.append((best,sum(weights)))
            self.steps.append((v,neighbors,choices))
            factors.append((neighbors,reduced))
        self.floor,self.count = 0,1
        for scope,table in factors:
            if scope:
                raise ArithmeticError("uneliminated ground-chart factor")
            self.floor += table[0][0]
            self.count *= table[0][1]

    def draw_old(self,rng):
        phase = self.fixed
        for v,neighbors,choices in reversed(self.steps):
            zero,one = choices[packed_bits(phase,neighbors)]
            phase |= int(rng.randrange(zero+one)>=zero)<<v
        return self.shore ^ sum(((phase >> label)&1)<<v for v,label in enumerate(self.labels))


class ContractedSpinLaw(OrdinarySpinLaw):
    def _prepare_ground(self,graph,shore,upper):
        self._prepare_charts(graph,shore,upper,extra_width=0)

    def _prepare_charts(self,graph,shore,upper,*,extra_width):
        self.shore = shore
        self.budget = 3*self.deficit+1
        self.groups = plane_edge_classes(graph,self.budget)
        self.width_bound = 18*self.budget+extra_width
        self.charts = [GroundChart(self,quotient_labels(self.n,group),self.width_bound)
                       for group in self.groups]
        self.floor = min(chart.floor for chart in self.charts)
        if self.floor>upper:
            raise ArithmeticError("contraction charts missed a known feasible ground bound")
        self.best = tuple(chart for chart in self.charts if chart.floor==self.floor)
        self._envelope = sum(chart.count for chart in self.best)

    @property
    def ground_envelope(self):
        return self._envelope

    def coverage(self,old):
        return sum(all(((old>>a)^(old>>b))&1 for a,b in group) for group in self.groups)

    def try_ground(self,rng):
        index = rng.randrange(self.ground_envelope)
        for chart in self.best:
            if index < chart.count:
                break
            index -= chart.count
        old = chart.draw_old(rng)
        if rng.randrange(self.coverage(old)):
            return None
        return self._fill_interiors(old,rng)

    def ground_word(self,rng):
        while True:
            word = self.try_ground(rng)
            if word is not None:
                return word

    @cached_property
    def g(self):
        """Count the union, including overlapping optimal clean charts exactly once."""
        if len(self.best)==1:
            return self.best[0].count
        coefficients = Counter()
        eligible = [group for group,chart in zip(self.groups,self.charts,strict=True)
                    if chart.floor==self.floor]
        for size in range(1,len(eligible)+1):
            for subset in combinations(eligible,size):
                labels = quotient_labels(self.n,(e for group in subset for e in group))
                coefficients[labels] += (-1)**(size+1)
        known = {chart.labels:chart for chart in self.best}
        count = 0
        for labels,coefficient in coefficients.items():
            if coefficient:
                chart = known.get(labels)
                if chart is None:
                    chart = GroundChart(self,labels,self.width_bound)
                if chart.floor==self.floor:
                    count += coefficient*chart.count
        if not 0 < count <= self.ground_envelope:
            raise ArithmeticError("inconsistent union count")
        return count


class ContractedReference(FewFieldReference):
    spin_law = ContractedSpinLaw


class NumberedContractedSAT(NumberedFewFieldSAT):
    reference = ContractedReference
