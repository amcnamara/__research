"""Recover a fixed excess above the original floor by disjoint frozen-interior sectors."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from types import SimpleNamespace

import networkx as nx

from conditional_accuracy_for_general_prism_matching_counts import root_budget
from few_field_draws_from_numbered_ornamented_sat_stars import local_prices
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, ReceivedMatchingReference
from signed_prism_ports_as_general_perfect_matchings import GeneralShore


@cache
def fillings(a,b,excess):
    prices = local_prices(0,a,b)
    assert min(prices) == -5+a*b
    return tuple(i for i,x in enumerate(prices) if x == -5+a*b+excess)


def old_cuts(n,ends,budget):
    graph = nx.MultiGraph()
    graph.add_nodes_from(range(n))
    graph.add_edges_from(ends)
    if (n <= 0 or set(graph) != set(range(n)) or not nx.is_connected(graph)
            or not nx.is_bipartite(graph) or any(d!=3 for _,d in graph.degree)):
        raise ValueError("expected a connected bipartite cubic base")
    tree = list(nx.bfs_edges(graph,0))
    descendants = [1<<v for v in range(n)]
    for a,b in reversed(tree):
        descendants[a] |= descendants[b]
    def boundary(mask):
        return sum(((mask>>a ^ mask>>b)&1)<<i for i,(a,b) in enumerate(ends))
    flips = [(descendants[b],boundary(descendants[b])) for a,b in tree]
    old = sum(c<<i for i,c in nx.bipartite.color(graph).items())
    for count in range(min(n-1,3*budget)+1):
        for cuts in combinations(flips,count):
            x,defects = old,0
            for mask,delta in cuts:
                x ^= mask
                defects ^= delta
            if defects.bit_count() > 3*budget:
                continue
            equal = tuple(i for i in range(len(ends)) if defects>>i & 1)
            for y in (x,x ^ ((1<<n)-1)):
                loss = n//2 - y.bit_count() + sum(y>>ends[i][0]&1 for i in equal)
                if loss <= budget:
                    yield loss,y,equal


def exceptional_sets(ends,level,base,equal):
    mixed = tuple(i for i in range(len(ends)) if i not in equal)
    for number in range(min(level-base,len(mixed))+1):
        for extra in combinations(mixed,number):
            fixed = equal + extra
            # Every selected mixed edge spends at least one, each equal edge at least zero.
            for costs in product(range(level-base-number+1),repeat=len(fixed)):
                if sum(costs)+number != level-base:
                    continue
                inc = {i:c+int(j>=len(equal)) for j,(i,c) in enumerate(zip(fixed,costs,strict=True))}
                yield inc


def expand(n,free,base,short):
    return base | sum((short >> (n+12*i) & 4095) << (n+12*j) for i,j in enumerate(free))


@dataclass
class Sector:
    fixed: int
    free: tuple
    residual: GeneralShore

    @property
    def graph(self):
        return self.residual.graph

    def mass(self,count):
        return self.residual.mass(count)

    def draw(self,count,rng):
        return expand(self.residual.n,self.free,self.fixed,self.residual.draw(count,rng))


def project(n,ends,rows,x,costs,stats):
    """Substitute all old endpoints and each complete exceptional interior."""
    free = tuple(i for i in range(len(ends)) if i not in costs)
    sub = SimpleNamespace(n=n,ends=tuple(ends[i] for i in free))
    frozen = []
    for i,cost in costs.items():
        a,b = ends[i]
        frozen.append([w << (n+12*i) for w in fillings(x>>a&1,x>>b&1,cost)])
    restricted = []
    for _,mask,rhs in rows:
        short = sum((mask >> (n+12*j) & 4095) << (n+12*i) for i,j in enumerate(free))
        # Cheap incompatibility test including rows fixed by all optimal mixed-end choices.
        levels = {0}
        for i,(u,v) in enumerate(ends):
            part = mask >> (n+12*i) & 4095
            if part:
                effects = {(w & part).bit_count()%2 for w in fillings(x>>u&1,x>>v&1,costs.get(i,0))}
                levels = {h ^ k for k in levels for h in effects}
        if (rhs ^ ((mask & x).bit_count()%2)) not in levels:
            stats["inconsistent local masks"] += 1
            return
        restricted.append((mask,short,rhs))
    for group in product(*frozen):
        fixed = x | sum(group)
        active = []
        for mask,short,rhs in restricted:
            value = rhs ^ ((mask & fixed).bit_count()%2)
            if short:
                active.append((len(active),short,value))
            elif value:
                stats["empty fixed row"] += 1
                break
        else:
            stats["attempts"] += 1
            try:
                residual = GeneralShore(sub,x,active)
            except EmptyShore:
                stats["empty residual"] += 1
                continue
            # Unsupported tables are not empty. Let their ValueError reach the caller.
            stats["supported"] += 1
            yield Sector(fixed,free,residual)


def first_level(n,ends,rows,limit):
    if not isinstance(limit,int) or limit < 0:
        raise ValueError("supply a fixed nonnegative excess limit")
    stats = Counter()
    for level in range(limit+1):
        survivors = []
        for base,x,equal in old_cuts(n,ends,level):
            stats["cuts"] += 1
            for costs in exceptional_sets(ends,level,base,equal):
                stats["signatures"] += 1
                survivors.extend(project(n,ends,rows,x,costs,stats))
        if survivors:
            return level,survivors,stats
    raise ValueError("no compatible level inside the supplied limit")


class ShiftedMatchingReference(ReceivedMatchingReference):
    def __init__(self,reader,pins,observations,*,limit=1,weight=None):
        frame = reader.read_pins(pins)
        self.ref = reader.condition(frame) if weight is None else reader.condition(frame,weight)
        law = self.ref.spins
        if law.field or law.uncut or not 0 < (1<<law.N)*law.q <= 1:
            raise ValueError("expected a homogeneous bipartite base at the registered precision")
        if law.floor != -5*len(law.ends)-law.n//2:
            raise ArithmeticError("the acquired unconstrained floor disagrees with the cubic identity")
        self.native = reader.native
        observations = tuple((tuple(ns),v) for ns,v in observations)
        self.touched = set(pins).union(a for ns,_ in observations for a in ns)
        self.fiber = NamedParityFiber(reader.native,self.ref,observations)
        self.excess,self.shores,self.stats = first_level(law.n,law.ends,self.fiber.logical,limit)
        # Keep the previous rejection sampler, with its origin shifted to the proved floor.
        self.law = SimpleNamespace(floor=law.floor+self.excess,energy=law.energy,q=law.q)

    def logical_draw(self,rng,*,epsilon=Fraction(1,100),estimate=None):
        size = len(self.shores)+sum(len(s.graph) for s in self.shores)
        count = root_budget(size,epsilon,rng,estimate)
        return self.choose_logical(rng,count)

    def pair_value(self,query,raw):
        """Read two actual unmeasured name values on a sampled canonical exterior."""
        native = self.native
        positions = {abs(native.mapping[v]):(i,int(native.mapping[v]<0))
                     for i,v in enumerate(native.sites)}
        if len(query)!=2 or len(set(query))!=2 or any(a not in positions or a in self.touched for a in query):
            raise ValueError("expected two distinct free unmeasured names")
        return tuple(1 ^ positions[a][1] ^ (raw>>positions[a][0] & 1) for a in query)


def numbered_pair(printed,pins,observations,query,rng,*,limit=1,epsilon=Fraction(1,100)):
    """Original repeated print; use the actual repetition count acquired from the clauses."""
    reader = NumberedCyclicSAT(printed)
    model = ShiftedMatchingReference(reader,pins,observations,limit=limit)
    return model.pair_value(query,model.draw(rng,epsilon=epsilon))
