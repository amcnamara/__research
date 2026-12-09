"""Sample the normalized buffered SAT word over an odd cubic old host with few uncut edge copies."""

from collections import Counter
from dataclasses import dataclass
from functools import cached_property
from itertools import combinations

import networkx as nx

from contracting_clean_phases_in_buffered_planar_sat import (
    ContractedReference, ContractedSpinLaw, GroundChart, NumberedContractedSAT,
    plane_edge_classes, quotient_labels,
)


def weighted_plane_cut(graph):
    """A dual minimum T-join on the skeleton, with each original multiplicity as its cost."""
    if not graph or set(graph)!=set(range(len(graph))):
        raise ValueError("expected the consecutively numbered original vertices")
    weights = Counter(tuple(sorted(edge)) for edge in graph.edges())
    skeleton = nx.Graph()
    skeleton.add_nodes_from(graph)
    skeleton.add_edges_from(sorted(weights))
    planar,embedding = nx.check_planarity(skeleton)
    if not planar or nx.number_of_selfloops(skeleton) or not nx.is_connected(skeleton):
        raise ValueError("the cut reader requires a connected loopless planar host")
    seen,face_of = set(),{}
    odd = []
    number = 0
    for u in sorted(skeleton):
        for v in embedding.neighbors_cw_order(u):
            if (u,v) in seen:
                continue
            walk = embedding.traverse_face(u,v,seen)
            if len(walk)%2:
                odd.append(number)
            for x,y in zip(walk,walk[1:]+walk[:1],strict=True):
                face_of[x,y] = number
            number += 1
    dual = nx.Graph()
    dual.add_nodes_from(range(number))
    for (u,v),weight in sorted(weights.items()):
        a,b = face_of[u,v],face_of[v,u]
        if a!=b and (not dual.has_edge(a,b) or weight<dual[a][b]["weight"]):
            dual.add_edge(a,b,weight=weight,support=(u,v))
    metric = nx.Graph()
    metric.add_nodes_from(odd)
    paths = {}
    for i,a in enumerate(odd):
        distances,from_a = nx.single_source_dijkstra(dual,a)
        for b in odd[i+1:]:
            metric.add_edge(a,b,weight=distances[b])
            paths[a,b] = from_a[b]
    matched = nx.min_weight_matching(metric)
    if 2*len(matched)!=len(odd):
        raise ArithmeticError("the plane dual terminals were not paired")
    deleted = set()
    for a,b in matched:
        path = paths[min(a,b),max(a,b)]
        for x,y in zip(path,path[1:]):
            deleted.symmetric_difference_update((dual[x][y]["support"],))
    color = {min(skeleton):0}
    for u,v in nx.bfs_edges(skeleton,min(skeleton)):
        color[v] = color[u]^1^int(tuple(sorted((u,v))) in deleted)
    bad = {edge for edge in weights if color[edge[0]]==color[edge[1]]}
    value = sum(weights[edge] for edge in bad)
    if bad!=deleted or value!=sum(metric[a][b]["weight"] for a,b in matched):
        raise ArithmeticError("the minimum join disagrees with the recovered physical cut")
    good = skeleton.copy()
    good.remove_edges_from(bad)
    if not nx.is_connected(good):
        raise ArithmeticError("a positive-weight maximum cut has a disconnected crossing graph")
    return sum(bit<<v for v,bit in color.items()),tuple(sorted(bad)),value,good


class NearCutSpinLaw(ContractedSpinLaw):
    def _reference_cut(self,graph):
        shore,self.bad,self.uncut,self.good = weighted_plane_cut(graph)
        if len(self.bad)!=self.uncut or len({v for e in self.bad for v in e})!=2*self.uncut:
            raise ArithmeticError("uncut edges of a cubic maximum cut must be a matching")
        return shore,self.uncut

    def _prepare_ground(self,graph,shore,upper):
        self.trial_upper = upper
        self._prepare_charts(self.good,shore,upper,extra_width=len(self.bad))


class NearCutReference(ContractedReference):
    require_bipartite = False
    spin_law = NearCutSpinLaw

    def independent_old_sites(self,named):
        """Prune selected original neighbors. A clean minimizing draw gives a maximum set."""
        selected = {i for i,v in enumerate(self.nodes[:len(self.old)])
                    if ((named&self.bundles[v]).bit_count()&1)^self.gauge[v]}
        for u,v in self.ends:
            if u in selected and v in selected:
                selected.remove(u)
        return selected


class NumberedNearCutSAT(NumberedContractedSAT):
    reference = NearCutReference


def phase_pins(labels,old_pins,bits,shore):
    pins = {}
    for v in old_pins:
        value = ((bits^shore)>>v)&1
        if pins.setdefault(labels[v],value)!=value:
            return None
    return pins


@dataclass
class EndpointSection:
    bits: int
    floor: int
    charts: tuple
    groups: tuple
    envelope: int
    width: int

    def old_trial(self,law,rng):
        rank = rng.randrange(self.envelope)
        for chart in self.charts:
            if rank<chart.count:
                break
            rank -= chart.count
        old = chart.draw_old(rng)
        coverage = sum(all(((old>>a)^(old>>b))&1 for a,b in group) for group in self.groups)
        if rng.randrange(coverage):
            return None
        return old

    def ground_trial(self,law,rng):
        old = self.old_trial(law,rng)
        return None if old is None else law._fill_interiors(old,rng)

    def ground_count(self,law,endpoints):
        if len(self.charts)==1:
            return self.charts[0].count
        count = 0
        for size in range(1,len(self.groups)+1):
            for groups in combinations(self.groups,size):
                labels = quotient_labels(law.n,(e for group in groups for e in group))
                pins = phase_pins(labels,endpoints,self.bits,law.shore)
                if pins is None:
                    continue
                chart = GroundChart(law,labels,self.width,phase_pins=pins)
                if chart.floor==self.floor:
                    count += (-1)**(size+1)*chart.count
        return count


class ConditionedEndpointSampler:
    """Price and mix the original temperature sectors after conditioning one endpoint per bad support."""
    def __init__(self,law):
        self.law = law
        self.endpoints = tuple(sorted({u for u,_ in law.bad}))
        self.mask = sum(1<<v for v in self.endpoints)
        self.free = law.N-len(self.endpoints)
        a,b = law.q.numerator,law.q.denominator
        self.sections = []
        all_old = (1<<law.n)-1
        old_field = law.field&all_old
        trials = (law.shore,all_old^law.shore,law.shore|old_field,(all_old^law.shore)|old_field)
        for small in range(1<<len(self.endpoints)):
            bits = sum(((small>>i)&1)<<v for i,v in enumerate(self.endpoints))
            upper = min(law.old_price((x&~self.mask)|bits)[0] for x in trials)
            deficit = law.deficit + upper-law.trial_upper
            if not 0<=deficit<=law.uncut//2+2*len(self.endpoints)+4*law.field.bit_count():
                raise ArithmeticError("inconsistent conditional deficit")
            count = 3*deficit+1
            groups = plane_edge_classes(law.good,count)
            entries = []
            for group in groups:
                labels = quotient_labels(law.n,group)
                pins = phase_pins(labels,self.endpoints,bits,law.shore)
                if pins is not None:
                    entries.append((group,GroundChart(law,labels,18*count,phase_pins=pins)))
            floor = min(chart.floor for _,chart in entries)
            eligible,best = zip(*((group,chart) for group,chart in entries if chart.floor==floor))
            self.sections.append(EndpointSection(bits,floor,best,eligible,sum(c.count for c in best),18*count))
        self.floor = min(section.floor for section in self.sections)
        highest = max(section.floor for section in self.sections)
        self.tickets = [(section.envelope*b+(1<<self.free)*a)
                        *a**(section.floor-self.floor)*b**(highest-section.floor)
                        for section in self.sections]
        self.total = sum(self.tickets)

    def draw(self,rng):
        law = self.law
        a,b = law.q.numerator,law.q.denominator
        while True:
            index = rng.randrange(self.total)
            for section,tickets in zip(self.sections,self.tickets,strict=True):
                if index<tickets:
                    break
                index -= tickets
            ground = section.envelope*b
            if rng.randrange(ground+(1<<self.free)*a)<ground:
                word = section.ground_trial(law,rng)
                if word is not None:
                    return word
            else:
                word = (rng.getrandbits(law.N)&~self.mask)|section.bits
                gap = law.energy(word)-section.floor
                if gap<0:
                    raise ArithmeticError("a conditioned chart missed its ground")
                if gap and rng.randrange(b**(gap-1))<a**(gap-1):
                    return word


class EndpointSpinLaw(NearCutSpinLaw):
    def _prepare_ground(self,graph,shore,upper):
        self.shore,self.trial_upper = shore,upper
        self.conditioned = ConditionedEndpointSampler(self)
        self.floor = self.conditioned.floor
        self.best_sections = tuple(s for s in self.conditioned.sections if s.floor==self.floor)

    @property
    def ground_envelope(self):
        return sum(section.envelope for section in self.best_sections)

    @cached_property
    def g(self):
        return sum(section.ground_count(self,self.conditioned.endpoints) for section in self.best_sections)

    def try_ground(self,rng):
        index = rng.randrange(self.ground_envelope)
        for section in self.best_sections:
            if index<section.envelope:
                return section.ground_trial(self,rng)
            index -= section.envelope
        raise ArithmeticError("empty ground proposal")

    def logical_draw(self,rng):
        return self.conditioned.draw(rng)


class EndpointReference(NearCutReference):
    spin_law = EndpointSpinLaw


class NumberedEndpointSAT(NumberedNearCutSAT):
    reference = EndpointReference
