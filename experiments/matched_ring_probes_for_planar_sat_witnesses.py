"""Extract a single exact-one witness from rounded marginals on a padded cubic incidence."""

from fractions import Fraction
from heapq import heappop, heappush
from math import prod

import networkx as nx
import numpy as np

from parsimonious_tubes_for_planar_cubic_sat import loss
from short_support_physical_parity_tables import minimum_feasible_word


def logarithmic_budget(probability):
    """The exact ceiling of log2(1/p), including dyadic endpoints."""
    p = Fraction(probability)
    if not 0 < p <= 1:
        raise ValueError("a positive probability lower bound is required")
    b = max(0, p.denominator.bit_length()-p.numerator.bit_length())
    return b + int((p.numerator << b) < p.denominator)


def search_radius(variables, layers, depth, edits, probability):
    b = logarithmic_budget(probability)
    if min(depth, edits) < 0 or layers < 1:
        raise ValueError("a nonempty deep band and nonnegative budgets are required")
    if edits:
        h = 2*edits//layers
        radius = h + (47*(b+1)+120*h+6)//7
    else:
        radius = 6*b
    colors = min(layers, depth+1)
    if layers >= 16*colors:
        radius = min(radius, 8*(edits+colors*b)//layers)
    return min(variables, radius)


def nearby_witness(rows, center, radius):
    """Translate each signed row to its allowed three-bit flips from the given word."""
    tables = []
    for row in rows:
        scope = tuple(abs(v)-1 for v in row)
        baseline = sum((center[i] ^ (v < 0)) << (2-k) for k,(i,v) in enumerate(zip(scope,row)))
        allowed = sum(1 << (baseline ^ singleton) for singleton in (1,2,4))
        tables.append((scope, allowed))
    flips = minimum_feasible_word(len(center), tables, maximum_weight=radius)
    if flips is None:
        return None
    return tuple(b ^ ((flips >> i) & 1) for i,b in enumerate(center))


class MatchedProbes:
    def __init__(self, tubes, depth):
        self.tubes = tubes
        self.depth = depth
        if depth < 0 or len(set(tubes.lengths)) != 1:
            raise ValueError("expected uniform padding and a nonnegative circuit depth")
        length = tubes.lengths[0]
        self.levels = range(depth//2, length)
        if not self.levels:
            raise ValueError("no layer is deeper than the circuit radius")
        m = len(tubes.old)
        variables = range(1,m+1)
        graph = nx.Graph((abs(v),m+1+j) for j,row in enumerate(tubes.old) for v in row)
        if set(graph) != set(range(1,2*m+1)) or any(d != 3 for _,d in graph.degree()):
            raise ValueError("expected a proper cubic incidence")
        matching = nx.bipartite.maximum_matching(graph, top_nodes=variables)
        self.ports = []
        for v in variables:
            j = matching[v]-m-1
            i = next(i for i,w in enumerate(tubes.old[j]) if abs(w) == v)
            self.ports.append((j,i,tubes.old[j][i] < 0))

    def site(self, variable, level):
        j,i,_ = self.ports[variable]
        return self.tubes.rings[j][level][i]

    def average_marginals(self, probability_one):
        means = []
        for v,(_,_,complement) in enumerate(self.ports):
            q = sum(probability_one(self.site(v,ell)) for ell in self.levels)/len(self.levels)
            means.append(1-q if complement else q)
        return tuple(means)

    def recover(self, probability_one, *, edits, probability):
        m = len(self.ports)
        radius = search_radius(m, len(self.levels), self.depth, edits, probability)
        center = tuple(int(q >= .5) for q in self.average_marginals(probability_one))
        return nearby_witness(self.tubes.old, center, radius)


def likely_witness(rows, probabilities, minimum_mass):
    """Visit product assignments in decreasing weight down to a certified inclusive cutoff."""
    probabilities = tuple(map(Fraction,probabilities))
    cutoff = Fraction(minimum_mass)
    if not 0 < cutoff <= 1 or any(not 0 <= q <= 1 for q in probabilities):
        raise ValueError("invalid probability or atom cutoff")
    m = len(probabilities)
    peak = tuple(max(q,1-q) for q in probabilities)
    heap = [(-prod(peak),0,0)]
    visits = 0
    while heap:
        minus,neg_depth,mask = heappop(heap)
        if -minus < cutoff:
            break
        i = -neg_depth
        if i == m:
            visits += 1
            word = tuple((mask >> j) & 1 for j in range(m))
            if loss(rows,word) == 0:
                return word, visits
            continue
        for b,w in enumerate((1-probabilities[i],probabilities[i])):
            bound = minus*w/peak[i]
            if -bound >= cutoff:
                heappush(heap,(bound,-i-1,mask | (b << i)))
    return None, visits


class LocalQubitCircuit:
    """Evaluate the actual backwards gate cone of a qubit on a product input."""

    def __init__(self, graph, layers, initial=None):
        self.layers = tuple(tuple(layer) for layer in layers)
        self.initial = {} if initial is None else initial
        for layer in self.layers:
            used = set()
            for sites,matrix in layer:
                if (len(sites) not in (1,2) or len(set(sites)) != len(sites) or used.intersection(sites)
                        or any(v not in graph for v in sites)
                        or (len(sites) == 2 and not graph.has_edge(*sites))):
                    raise ValueError("invalid or overlapping local gate")
                if matrix.shape != (2**len(sites),)*2:
                    raise ValueError("wrong gate shape")
                used.update(sites)

    def cone(self, output):
        sites = {output}
        schedule = []
        for layer in reversed(self.layers):
            retained = [(vs,gate) for vs,gate in layer if sites.intersection(vs)]
            sites.update(v for vs,_ in retained for v in vs)
            schedule.append(retained)
        return tuple(sorted(sites)), tuple(reversed(schedule))

    def probability_one(self, output):
        sites,schedule = self.cone(output)
        positions = {v:i for i,v in enumerate(sites)}
        state = np.array([1.0+0.0j])
        for v in sites:
            state = np.kron(state,self.initial.get(v,(1,0)))
        tensor = state.reshape((2,)*len(sites))
        for layer in schedule:
            for vs,gate in layer:
                axes = [positions[v] for v in vs]
                order = axes+[i for i in range(len(sites)) if i not in axes]
                front = tensor.transpose(order).reshape(2**len(vs),-1)
                tensor = (gate @ front).reshape(tensor.shape).transpose(np.argsort(order))
        selected = np.take(tensor,1,axis=positions[output])
        return float(np.vdot(selected,selected).real)
