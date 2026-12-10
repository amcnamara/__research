"""Disjoint two-name measurements and the exact unary ground sampler on the numbered SAT prism."""

from collections import deque
from dataclasses import dataclass
from math import prod

import networkx as nx

from canceling_unobserved_star_components_in_activity_polynomials import indices
from conditioned_cyclic_planar_sat_spin_words import ConditionalCyclicReference, edge_options, eliminate
from contracting_clean_phases_in_buffered_planar_sat import fill_order
from joining_planar_sat_ground_counts_at_received_cuts import draw_index
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
from named_parities_on_observed_planar_sat_fibers import physical_checks


@dataclass
class DisjointPortGraph:
    graph: nx.Graph
    prism: nx.Graph
    checks: tuple
    taps: tuple
    source_edges: int
    spare: int

    def physical(self, case):
        return physical_port_equations(case,self.checks)

    def decoder(self, case):
        return tuple(physical_spin_check(case,(site,),offset) for site,offset in self.taps)

    @property
    def ground_factor(self):
        return 3**(self.spare+3) * 2**(self.source_edges//2)


def physical_port_equations(case, checks):
    observations = []
    for u,v,target in checks:
        left,a = physical_spin_check(case,(u,),0)
        right,b = physical_spin_check(case,(v,),0)
        if len(left) != 30 or len(right) != 30:
            raise ValueError("expected two original thirty-name bundles")
        for j,names in enumerate(zip(left,right,strict=True)):
            observations.append((names,(target^a^b) if j==0 else 0))
    return tuple(observations)


def port_layout(variables, relations, prism_side=None, reserve=None):
    """Two service ports test noncollision. Using the third imposes exact-one."""
    degrees = [int(i==reserve) for i in range(variables)]
    for relation in relations:
        if len(relation) not in (2,3):
            raise ValueError("an edge relation uses two or three distinct service ports")
        for vertex,offset in relation:
            if not 0<=vertex<variables or offset not in (0,1):
                raise ValueError("invalid signed source occurrence")
            degrees[vertex] += 1
    lengths = [2*max(1,(d-1)//2) for d in degrees]
    used = 3+sum(lengths)+len(relations)
    side = max(4,2*((used+5)//6)) if prism_side is None else prism_side
    if not isinstance(side,int) or side<4 or side%2 or 3*side<used:
        raise ValueError("the supplied even prism is too small")
    prism = nx.circular_ladder_graph(side)
    edges = list(prism.edges())
    shore = nx.bipartite.color(prism)

    def ports(edge):
        left,right = edges[edge]
        start = len(prism)+12*edge
        active = start+(0 if shore[left] else 5)
        inactive = start+(5 if shore[left] else 0)
        zero_middle = start+(0 if shore[right]==0 else 1)
        return active,inactive,zero_middle

    # Two separate readouts on the first edge exclude the other shore.
    _,inactive,_ = ports(0)
    checks = [(inactive+5,ports(1)[2],0),(inactive+6,ports(2)[2],0)]
    cursor = 3
    taps,available = [],[]
    for length in lengths:
        groups = []
        for j in range(length):
            active,_,_ = ports(cursor)
            cursor += 1
            # Each tuple is (physical spin coordinate, its xor with the input variable).
            phase = j%2
            groups.append(deque(((active+3,phase),(active+4,phase),(active+2,phase^1))))
        taps.append(groups[0][0])
        for first,second in zip(groups,groups[1:]):
            a,x = first.pop()
            b,y = second.popleft()
            checks.append((a,b,x^y))
        available.append(deque(port for group in groups for port in group))
    for row in relations:
        active,_,_ = ports(cursor)
        cursor += 1
        for (vertex,sign),position in zip(row,(5,6,3)):
            source,offset = available[vertex].popleft()
            checks.append((source,active+position,offset^sign))
    assert cursor == used
    assert len({v for u,w,_ in checks for v in (u,w)}) == 2*len(checks)
    probe = None if reserve is None else available[reserve].popleft()
    return prism,tuple(checks),tuple(taps),sum(lengths),len(edges)-used,probe


def compile_disjoint_ports(graph, prism_side=None):
    if (not len(graph) or graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph)
            or set(graph) != set(range(len(graph)))):
        raise ValueError("expected a nonempty numbered simple graph")
    edges = sorted(tuple(sorted(e)) for e in graph.edges())
    relations = [((u,0),(v,0)) for u,v in edges]
    prism,checks,taps,total,spare,_ = port_layout(len(graph),relations,prism_side)
    return DisjointPortGraph(graph,prism,checks,taps,total,spare)


class EmptyOriginalFloor(ValueError):
    pass


def unary_spins(fiber):
    mask = value = 0
    for _,row,rhs in fiber.logical:
        if row.bit_count() != 1:
            raise ValueError("expected a residual system of single-spin pins")
        mask |= row
        if rhs:
            value |= row
    return mask,value


class OriginalUnaryGrounds:
    """Filter the two unmeasured shores and their actual three local fillings at each edge."""

    def __init__(self, law, fiber):
        if law.uncut or law.field:
            raise ValueError("the original homogeneous bipartite ground law is required")
        mask,value = unary_spins(fiber)
        self.target,self.floor,self.n = fiber.target,law.floor,law.n
        self.choices,self.weights = [],[]
        old_mask = (1<<law.n)-1
        for old in (law.shore,law.shore^old_mask):
            if (old^value)&mask&old_mask:
                continue
            fills = []
            for j,(u,v) in enumerate(law.ends):
                local = edge_options(0,(old>>u)&1,(old>>v)&1,(0,)*12)[1][0]
                start = law.n+12*j
                keep = (mask>>start)&4095
                wants = value>>start
                fills.append(tuple(w for w in local if not ((w^wants)&keep)))
            weight = prod(map(len,fills))
            if weight:
                self.choices.append((old,fills))
                self.weights.append(weight)
        self.count = sum(self.weights)
        if not self.count:
            raise EmptyOriginalFloor("these pins exclude the entire original ground level")

    def measure(self):
        return {self.target:(self.floor,self.count)}

    def ground_word(self,target,floor,count,rng):
        if (target,floor,count) != (self.target,self.floor,self.count):
            raise ValueError("incorrect unary ground request")
        old,fills = self.choices[draw_index(self.weights,rng)]
        return old | sum(rng.choice(words) << (self.n+12*j) for j,words in enumerate(fills))


def prism_order(ends):
    graph = nx.Graph(ends)
    if len(graph)<=8:
        return fill_order(graph)
    # A rung is in two squares. Each rail edge is in one square on every longer even prism.
    mates = {}
    for u,v in graph.edges():
        squares = sum(b in graph[a] for a in graph[u] if a!=v for b in graph[v] if b!=u)
        if squares==2:
            if u in mates or v in mates:
                raise ValueError("ambiguous prism rung")
            mates[u],mates[v] = v,u
    if set(mates)!=set(graph):
        raise ValueError("missing prism rungs")
    rail = [min(graph)]
    previous = None
    while True:
        here = rail[-1]
        choices = sorted(set(graph[here])-{mates[here],previous})
        if not choices:
            raise ValueError("broken prism rail")
        following = choices[0]
        if following==rail[0]:
            break
        if following in rail:
            raise ValueError("repeated rail site")
        rail.append(following)
        previous=here
    order = [site for u in rail for site in (u,mates[u])]
    if len(order)!=len(graph) or set(order)!=set(graph):
        raise ValueError("incomplete prism order")
    order,width = fill_order(graph,order)
    if width>4:
        raise ValueError("prism order has excessive width")
    return order,width


class UnaryPrismMinima:
    """Sum over the old strip with each of the twelve-site interiors conditioned locally."""

    def __init__(self,law,fiber):
        mask,value = unary_spins(fiber)
        self.law,self.target = law,fiber.target
        self.order,self.width = prism_order(law.ends)
        self.sizes = {v:((value>>v&1,) if mask>>v&1 else (0,1)) for v in range(law.n)}
        self.factors = [((v,),{(a,):{0:(-a,1)} for a in (0,1)}) for v in range(law.n)]
        self.fills = []
        for j,ends in enumerate(law.ends):
            start = law.n+12*j
            keep = mask>>start & 4095
            marker = tuple((1<<i)&keep for i in range(12))
            sector = (value>>start)&keep
            table,options = {},{}
            for a in (0,1):
                for b in (0,1):
                    prices,words=edge_options(0,a,b,marker)
                    table[a,b]={0:prices[sector]}
                    options[a,b]=words[sector]
            self.factors.append((ends,table))
            self.fills.append(options)
        self.floor,self.count = self.minimum(self.sizes)

    def minimum(self,sizes):
        return eliminate(self.factors,sizes,self.order)[0]

    def measure(self):
        return {self.target:(self.floor,self.count)}

    def ground_word(self,target,floor,count,rng):
        if (target,floor,count)!=(self.target,self.floor,self.count):
            raise ValueError("incorrect constrained prism ground request")
        sizes=self.sizes.copy()
        old=0
        for v in self.order:
            choices=sizes[v]
            if len(choices)>1:
                ways=[]
                for a in choices:
                    sizes[v]=(a,)
                    price,number=self.minimum(sizes)
                    ways.append(number if price==floor else 0)
                sizes[v]=(choices[draw_index(ways,rng)],)
            old |= sizes[v][0]<<v
        word=old
        for j,(u,v) in enumerate(self.law.ends):
            values=self.fills[j][(old>>u)&1,(old>>v)&1]
            word |= rng.choice(values)<<(self.law.n+12*j)
        return word


class OriginalUnaryReference(ConditionalCyclicReference):
    def make_minima(self):
        try:
            return OriginalUnaryGrounds(self.law,self.fiber)
        except EmptyOriginalFloor:
            return UnaryPrismMinima(self.law,self.fiber)


def saturated_component_checks(native,reference,observations):
    """Read the exact remaining spin XORs of a matching of observed free physical names."""
    ref = reference
    owner = {site:i for i,v in enumerate(ref.nodes) for site in indices(ref.bundles[v])}
    graph = nx.Graph()
    graph.add_nodes_from(range(len(ref.nodes)))
    used = 0
    rhs = [ref.gauge[v] for v in ref.nodes]
    for pair,value in physical_checks(native,observations):
        if pair.bit_count()!=2 or pair & (used|ref.pinned):
            raise ValueError("the observations must be disjoint pairs of free names")
        used |= pair
        a,b = (owner[site] for site in indices(pair))
        graph.add_edge(a,b)
        rhs[a] ^= value
    equations = []
    for part in nx.connected_components(graph):
        if all(ref.bundles[ref.nodes[i]] & ~used == 0 for i in part):
            equations.append((sum(1<<i for i in part),sum(rhs[i] for i in part)%2))
    return tuple(sorted(equations))
