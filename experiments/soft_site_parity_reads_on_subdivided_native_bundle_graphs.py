"""Read fixed-strength raw-site probes using signed paths of thirty-site bundle parities."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import prod

import networkx as nx

from deleting_three_port_fano_junctions import Factor, cavity_odds, exact_small_odds, pin_problem
from planar_cold_responses_on_hidden_sixty_site_stars import pair
from rounding_noisy_conditionals_on_cold_sat_row_bases import COLD
from thermal_fano_exterior_sampling import ceil_log2


def path_partition(graph):
    core = {v for v in graph if graph.degree(v) != 2}
    if not core:
        core.update(next(iter(graph.edges)))
    unused = {pair(*e) for e in graph.edges}
    paths = []
    for a in sorted(core):
        for b in sorted(graph[a]):
            if pair(a,b) not in unused:
                continue
            path = [a,b]
            unused.remove(pair(a,b))
            while path[-1] not in core:
                v = path[-1]
                nxt = next(w for w in graph[v] if w!=path[-2])
                unused.remove(pair(v,nxt))
                path.append(nxt)
            paths.append(path)
    if unused:
        raise ValueError("paths must cover the connected bundle graph")
    return core,paths


def transfer(path, edges, fields, *, one=None, opposite=None):
    """Sum internal spins at fixed endpoint values, optionally marking one local event."""
    result = []
    for start in (0,1):
        mass = [int(start==0),int(start==1)]
        for i,(u,v) in enumerate(zip(path,path[1:])):
            edge = pair(u,v)
            factor = edges[edge]
            entry = [sum(mass[a]*factor[a^b] for a in (0,1)
                         if edge!=opposite or a!=b) for b in (0,1)]
            if i+1 < len(path)-1:
                entry = [entry[b]*fields[v][b]*int(one!=v or b==1) for b in (0,1)]
            mass = entry
        result.extend(mass)
    return tuple(map(F,result))


class ContractedSpinPaths:
    def __init__(self, graph, records, weight=COLD):
        if not graph.number_of_edges() or not nx.is_connected(graph) or nx.number_of_selfloops(graph):
            raise ValueError("the received pair graph must be connected and loop-free")
        if not 0 < weight <= 1:
            raise ValueError("a signed edge needs a positive weight at most one")
        self.graph = graph
        counts = defaultdict(Counter)
        for edge,sign in records:
            if sign not in (0,1) or not graph.has_edge(*edge):
                raise ValueError("each active row needs a received edge and a binary sign")
            counts[pair(*edge)][sign] += 1
        self.edges, self.influences = {}, {}
        for a,b in graph.edges:
            edge = pair(a,b)
            excess = counts[edge][0]-counts[edge][1]
            w = F(weight)**abs(excess)
            self.edges[edge] = (w,1) if excess < 0 else (1,w)
            self.influences[edge] = (1-w)/(1+w)
        self.core,self.paths = path_partition(graph)
        self.edge_path, self.interior_path = {}, {}
        sums = Counter()
        for index,path in enumerate(self.paths):
            factors = [pair(u,v) for u,v in zip(path,path[1:])]
            self.edge_path.update((edge,index) for edge in factors)
            self.interior_path.update((v,index) for v in path[1:-1])
            if path[0]!=path[-1]:
                contraction = prod(self.influences[e] for e in factors)
                sums[path[0]] += contraction
                sums[path[-1]] += contraction
        self.influence = max(sums.values(),default=F(0))

    def probability(self, fields, *, one=None, opposite=None, precision=F(1,2500), exact_cap=8):
        if (one is None)==(opposite is None) or not 0 < precision < 1:
            raise ValueError("query one site or one received edge at positive precision")
        if set(fields)!=set(self.graph) or any(len(v)!=2 or min(v)<=0 for v in fields.values()):
            raise ValueError("each bundle needs a pair of positive local weights")
        if len(self.core)>exact_cap and self.influence>F(3,4):
            raise ValueError("the supplied core exceeds the enumeration and contraction bounds")
        if len(self.core)>exact_cap and max(self.graph.degree(v) for v in self.core)>128:
            raise ValueError("the branching bound for the contracted core is 128")
        singles = {v:F(fields[v][1],fields[v][0]) for v in self.core}
        factors, tables = [], []
        for path in self.paths:
            table = transfer(path,self.edges,fields)
            tables.append(table)
            a,b = path[0],path[-1]
            if a==b:
                singles[a] *= table[3]/table[0]
            else:
                factors.append(Factor((a,b),table))
        spans = {v:ceil_log2(max(o,1/o)) for v,o in singles.items()}
        for f in factors:
            charge = ceil_log2(max(f.values)/min(f.values))
            for v in f.sites:
                spans[v] += charge
        depth, remainder = 0, F(max(spans.values(),default=0))
        if len(self.core)>exact_cap:
            while remainder > precision:
                remainder *= self.influence
                depth += 1

        def chance(site, unary, binary):
            if len(unary) <= exact_cap:
                odds = exact_small_odds(site,unary,binary)
            else:
                odds = cavity_odds(site,unary,binary,depth)
            return odds/(1+odds)

        if one in self.core:
            return chance(one,singles,factors)
        index = self.interior_path[one] if one is not None else self.edge_path[pair(*opposite)]
        path,table = self.paths[index],tables[index]
        marked = transfer(path,self.edges,fields,one=one,opposite=pair(*opposite) if opposite else None)
        a,b = path[0],path[-1]
        pa = chance(a,singles,factors)
        result = 0
        for va,wa in enumerate((1-pa,pa)):
            if a==b:
                result += wa*marked[3*va]/table[3*va]
            else:
                unary,binary = pin_problem(a,va,singles,factors)
                pb = chance(b,unary,binary)
                result += wa*sum(w*marked[2*va+vb]/table[2*va+vb] for vb,w in enumerate((1-pb,pb)))
        return result


class RawBundleProbes:
    """Use one adjacent bundle pair to realize the 59-site reference on received names."""
    def __init__(self, bundles, graph, records, *, exact_cap=8):
        self.bundles = [tuple(sites) for sites in bundles]
        self.group = {v:i for i,sites in enumerate(self.bundles) for v in sites}
        if any(len(set(sites))!=30 for sites in self.bundles) or len(self.group)!=30*len(self.bundles):
            raise ValueError("the raw names must form disjoint thirty-site bundles")
        self.left,self.right = pair(*min(graph.edges))
        self.special = self.bundles[self.right][-1]
        anchor_sites = self.bundles[self.left]+self.bundles[self.right][:-1]
        self.reference = sum(1<<j for j in anchor_sites)
        self.sites = sorted(set(self.group)-set(anchor_sites)-{self.special})+[self.special]
        self.scopes = [self.reference | (1<<j) for j in self.sites]
        self.chart = ContractedSpinPaths(graph,records)
        self.exact_cap = exact_cap

    def read(self, history, scope, copies):
        remaining = scope ^ self.reference
        if remaining.bit_count()!=1 or self.reference & remaining or copies<1:
            raise ValueError("query an original site outside the physical reference")
        site = remaining.bit_length()-1
        previous = defaultdict(list)
        seen = set()
        for old,bit in history:
            outside = old ^ self.reference
            v = outside.bit_length()-1
            if outside.bit_count()!=1 or v in seen or v==self.special or self.reference & outside or bit not in (0,1):
                raise ValueError("a prefix must use distinct ordinary probes before the special edge")
            seen.add(v)
            previous[self.group[v]].append(bit)
        if site in seen:
            raise ValueError("the current site must be fresh")
        bundle = self.group[site]
        if site!=self.special and len(previous[bundle])<29:
            return F(1,2)
        w = COLD**copies
        u = (1-w)/(1+w)
        fields = {v:(1,1) for v in self.chart.graph}
        for v,labels in previous.items():
            if len(labels)==30:
                signed = (-1)**(sum(labels)%2)*u**30
                fields[v] = (1+signed,1-signed)
        if site==self.special:
            return self.chart.probability(fields,opposite=pair(self.left,self.right),exact_cap=self.exact_cap)
        p = self.chart.probability(fields,one=bundle,exact_cap=self.exact_cap)
        return (1-(-1)**(sum(previous[bundle])%2)*u**29*(1-2*p))/2
