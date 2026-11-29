"""Condition independent vote-chart components while retaining their shared physical anchor."""

from fractions import Fraction as F
from math import prod

from conditional_vote_chart_counts import assignments, component_interval, free_components
from correcting_failed_three_scope_paths import exchange_steps
from passive_packet_perfect_sample import coin, weighted_index


def _scaled_tables(tables, scales):
    endpoints = []
    factors = []
    for local, factor in zip(tables,scales,strict=True):
        endpoint = []
        factor = F(factor)
        for i,table in enumerate(local):
            peak = max(table.values())
            endpoint.append((i,{key:F(value,peak) for key,value in table.items()}))
            factor *= peak
        endpoints.append(endpoint)
        factors.append(factor)
    return endpoints,factors


def _path_ratio(endpoints, factors, draw_bits, source, rng):
    ratio = factors[1-source]/factors[source]
    for _,i,before,after in exchange_steps(*endpoints,reverse=bool(source)):
        key = draw_bits(i,before,rng)
        ratio *= after[key]/before[key]
    return ratio


def anchor_ratio(tables, scales, draw_bits, source, rng):
    """An oriented annealed ratio. Only the changing component needs a fresh draw."""
    endpoints,factors = _scaled_tables(tables,scales)
    return _path_ratio(endpoints,factors,draw_bits,source,rng)


def choose_anchor(tables, scales, draw_bits, rng):
    """Race the two incoming accepted arrows to sample the exact anchor law."""
    endpoints,factors = _scaled_tables(tables,scales)
    if endpoints[0] == endpoints[1]:
        return weighted_index(factors,rng)
    while True:
        target = rng.randrange(2)
        ratio = _path_ratio(endpoints,factors,draw_bits,1-target,rng)
        if coin(min(F(1),ratio),rng):
            return target


class _LocalSource:
    def __init__(self, law, index, component, forced, touched):
        self.law, self.index, self.component = law,index,component
        self.sites = tuple(sorted(component))
        self.forced, self.touched = forced,touched
        self.states = None
        names = tuple(law.names[i] for i in self.sites)
        free = tuple(v for v in names if v not in forced)
        if len(free) <= max(8,len(forced)+len(touched)):
            center = law.centers[index]
            origin_weight = law.integer_mass(law.histograms[center])
            self.states = []
            for bits in assignments(free):
                raw = bits | forced
                mask = sum((raw[law.names[i]] ^ (center >> i & 1)) << i for i in self.sites)
                weight = F(law.integer_mass(law.histogram(center ^ mask)),origin_weight)
                self.states.append((raw,self.key(raw),weight))

    def key(self, raw):
        return tuple(raw[v] for v in self.touched)

    def draw(self, table, rng):
        if self.states is not None:
            weights = [weight*table[key] for _,key,weight in self.states]
            return self.states[weighted_index(weights,rng)][0]

        gas = self.law.gases[self.index]
        center = self.law.centers[self.index]
        peak = max(table.values())
        while True:
            groups = gas.sample(self.component,rng)
            mask = center ^ sum(1 << i for group in groups for i in group)
            raw = {self.law.names[i]:(mask >> i)&1 for i in self.sites}
            if all(raw[v] == b for v,b in self.forced.items()) and coin(F(table[self.key(raw)],peak),rng):
                return raw

    def interval(self, table, epsilon):
        if self.states is not None:
            total = sum(weight*table[key] for _,key,weight in self.states)
            return total,total
        low = high = F(0)
        for key,value in table.items():
            pins = self.forced | dict(zip(self.touched,key))
            a,b = component_interval(self.law,self.index,self.component,pins,epsilon)
            low += value*a
            high += value*b
        return low,high


class CoveredEvidence:
    """Independent component laws conditional on a given compatible baseline and anchor."""

    def __init__(self, evidence, baseline):
        self.evidence = evidence
        law = evidence.law
        index,_,self.fixed = baseline
        self.index = index
        parts = free_components(law,self.fixed)
        owner = {v:i for i,part in enumerate(parts) for v in part}
        position = {v:i for i,v in enumerate(law.names)}
        rows = [[] for _ in parts]
        constant_rows = []
        for row in evidence.rows:
            unpinned = [abs(v) for v in law.clauses[row] if abs(v) not in evidence.raw]
            if unpinned:
                rows[owner[unpinned[0]]].append(row)
            else:
                constant_rows.append(row)
        self.components = []
        self.tables = {a:[] for a in evidence.anchors}
        self.scales = {a:prod((evidence.fiber(row,evidence.raw,a)[0] for row in constant_rows),start=F(1))
                       for a in evidence.anchors}
        touched = set(evidence.free_touched)
        for part,local_rows in zip(parts,rows):
            forced = {v:evidence.raw[v] for v in part if v in evidence.raw}
            sites = tuple(v for v in part if v in touched)
            component = frozenset(position[v] for v in part)
            self.components.append(_LocalSource(law,index,component,forced,sites))
            for a in evidence.anchors:
                table = {}
                for bits in assignments(sites):
                    raw = evidence.raw | bits
                    key = tuple(raw[v] for v in sites)
                    table[key] = prod((evidence.fiber(row,raw,a)[0] for row in local_rows),start=F(1))
                self.tables[a].append(table)

    def partition_interval(self, epsilon):
        evidence,law = self.evidence,self.evidence.law
        width = F(epsilon)/(2*max(1,len(self.components)))
        low = high = F(0)
        for a in evidence.anchors:
            lo = hi = self.scales[a]
            for component,table in zip(self.components,self.tables[a]):
                x,y = component.interval(table,width)
                lo *= x
                hi *= y
            low += lo
            high += hi
        center = law.centers[self.index]
        factor = law.unit**len(law.clauses)*law.integer_mass(law.histograms[center])/(1 << len(evidence.pads))
        return factor*low,factor*high

    def sample(self, rng):
        if len(self.evidence.anchors)==1:
            a = self.evidence.anchors[0]
        else:
            scales = [self.scales[0],self.scales[1]]
            tables = [[],[]]
            variable = []
            for j,component in enumerate(self.components):
                if component.states is not None:
                    for a in (0,1):
                        scales[a] *= component.interval(self.tables[a][j],F(1))[0]
                else:
                    variable.append(component)
                    for a in (0,1):
                        tables[a].append(self.tables[a][j])

            def draw_bits(i, table, generator):
                return variable[i].key(variable[i].draw(table,generator))

            a = choose_anchor(tables,scales,draw_bits,rng)
        raw = dict(self.fixed)
        for component,table in zip(self.components,self.tables[a]):
            raw.update(component.draw(table,rng))
        return self.evidence.complete(raw,rng,a)
