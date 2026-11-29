"""Exact cold sampling and relative counting on the bipartite frustrated Walsh family."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from math import comb, prod
from random import SystemRandom

import networkx as nx

from bounded_activity_chart_choice import partition_bounds
from budgeted_cuts_on_euler_clause_orders import certified_visits
from heat_bath_at_biased_equality_junctions import bernoulli
from parity_scores_at_five_row_junctions import COLD, thermal_table
from passive_packet_perfect_sample import perfect_gas
from recovering_signed_five_row_paths import recover_printed_junctions
from sampling_the_rank_one_walsh_source import paired_port_slices, port_error, sign
from winding_at_signed_five_row_junctions import complete_source_word


MASK = (1 << 32) - 1
ENVELOPE = F(1, 1 << 700)
WALSH = tuple(tuple((-1)**((i & j).bit_count() % 2) for j in range(16)) for i in range(16))


def transform(vector):
    """Unnormalized real Walsh transform on the four-dimensional Boolean cube."""
    values = list(vector)
    for step in (1, 2, 4, 8):
        for start in range(0, 16, 2*step):
            for j in range(start, start+step):
                a, b = values[j], values[j+step]
                values[j], values[j+step] = a+b, a-b
    return tuple(values)


def compression(raw):
    return tuple(1-((raw >> (2*i)) & 1)-((raw >> (2*i+1)) & 1) for i in range(16))


def power_sum(left, right):
    return sum(a*b for a,b in zip(compression(left), transform(compression(right))))


def saturated(vector):
    return sum(3 << (2*i) for i,a in enumerate(vector) if a < 0)


def project(raw):
    return min(raw, raw ^ MASK)


@cache
def bent_phases():
    phases = []
    for signs in range(1 << 15):
        vector = tuple(1-2*((signs >> i) & 1) for i in range(16))
        dual = transform(vector)
        if all(abs(a) == 4 for a in dual):
            phases.append((saturated(vector), project(saturated(dual))))
    return tuple(phases)


def signed_twins(matrix):
    """Pair proportional rows and retain the signed pair in native index order."""
    groups = defaultdict(list)
    for i,row in enumerate(matrix):
        groups[tuple(row[0]*a for a in row)].append(i)
    if len(groups) != 16 or any(len(g) != 2 for g in groups.values()):
        raise ValueError("each Walsh coordinate must have exactly two raw copies")
    return tuple((i+1, matrix[i][0]*matrix[j][0]*(j+1)) for i,j in sorted(groups.values()))


def starting_frame(matrix):
    """Label dephased Sylvester rows by the four characters generating them."""
    first = matrix[0]
    masks = [sum(1 << j for j,a in enumerate(row) if a*row[0]*first[j]*first[0] < 0)
             for row in matrix]
    coordinates = {0:0}
    for mask in masks:
        if mask not in coordinates:
            offset = len(coordinates)
            coordinates.update({m ^ mask: i+offset for m,i in coordinates.items()})
    if len(coordinates) != 16 or set(masks) != set(coordinates):
        raise ValueError("the dephased root slice is not a four-generator Walsh table")
    frame = [None]*16
    for i,mask in enumerate(masks):
        frame[coordinates[mask]] = matrix[i][0]*(i+1)
    return tuple(frame)


def opposite_frame(matrix, frame):
    """Match each opposite-shore column to a character up to its free sign."""
    lookup = {col:i for i,col in enumerate(WALSH)}
    opposite = [None]*16
    for j in range(16):
        col = tuple(sign(index)*matrix[abs(index)-1][j] for index in frame)
        label = lookup.get(tuple(a*col[0] for a in col))
        if label is None or opposite[label] is not None:
            raise ValueError("edge does not transport the signed Walsh coordinates")
        opposite[label] = col[0]*(j+1)
    return tuple(opposite)


def compressed_walsh_slices(clauses):
    """Return native blocks, graph, signed twin indices, directed matrices and edge ports."""
    blocks, slices = paired_port_slices(clauses)
    graph = nx.Graph()
    graph.add_nodes_from(range(len(blocks)))
    twins, matrices, ports = {}, {}, {}
    for u,v,p,q,matrix in slices:
        left = signed_twins(matrix)
        right = signed_twins(tuple(zip(*matrix)))
        for vertex,matching in ((u,left),(v,right)):
            if twins.setdefault(vertex,matching) != matching:
                raise ValueError("incident slices disagree about the signed local twins")
        reduced = tuple(tuple(matrix[i-1][j-1] for j,_ in right) for i,_ in left)
        matrices[u,v], matrices[v,u] = reduced, tuple(zip(*reduced))
        ports[u,v] = (p,q)
        graph.add_edge(u,v)
    return blocks,graph,twins,matrices,ports


def named_walsh_blocks(blocks, twins, frames):
    """Place the two signed original names at each coordinate of a verified local frame."""
    named = []
    for v,block in enumerate(blocks):
        names = []
        for index in frames[v]:
            for copy in twins[v][abs(index)-1]:
                names.append(sign(index)*sign(copy)*block[abs(copy)-1])
        named.append(tuple(names))
    return tuple(named)


def named_walsh_frames(blocks, graph, twins, matrices, ports, frames):
    """Verify every signed edge, and map homogeneous Walsh spins to original names."""
    edges = []
    for (u,v),(p,q) in ports.items():
        transported = opposite_frame(matrices[u,v],frames[u])
        scalar = sign(transported[0])*sign(frames[v][0])
        if any(i != scalar*j for i,j in zip(transported,frames[v])):
            raise ValueError("a closed path permutes the Walsh coordinates")
        edges.append((u,v,scalar*p,scalar*q))
    neighbors = tuple(tuple(sorted(graph[v])) for v in range(len(blocks)))
    return named_walsh_blocks(blocks,twins,frames),tuple(edges),neighbors


def decode_bipartite_walsh(clauses):
    blocks,graph,twins,matrices,ports = compressed_walsh_slices(clauses)
    certified_visits(graph)
    if not nx.is_bipartite(graph):
        raise ValueError("the alternating-dual chart requires a bipartite base")
    root = 0
    frames = {root:starting_frame(matrices[root,min(graph[root])])}
    shores = {root:0}
    for u,v in nx.bfs_edges(graph,root):
        frames[v] = opposite_frame(matrices[u,v],frames[u])
        shores[v] = 1-shores[u]
    named,edges,neighbors = named_walsh_frames(blocks,graph,twins,matrices,ports,frames)
    return named,edges,tuple(shores[v] for v in range(len(blocks))),neighbors


@cache
def relative_edge(ratio, magnitude):
    if magnitude == 64:
        return F(1)
    a,b = ratio.as_integer_ratio()
    return F((a*b)**(64-magnitude)*(a**magnitude+b**magnitude)**2,(a**64+b**64)**2)


def named_assignments(size):
    """Stream complete raw words without allocating the exponential alphabet product."""
    for index in range(1 << (32*size)):
        yield tuple((index >> (32*i)) & MASK for i in range(size))


class BipartiteHadamardLaw:
    component_envelope = ENVELOPE

    def __init__(self, clauses, decorated=False):
        self.clauses = tuple(tuple(row) for row in clauses)
        self.decorated = decorated
        self.output_coordinates = None
        self.blocks,self.edges,self.shores,self.neighbors = decode_bipartite_walsh(self.clauses)
        self.n = len(self.blocks)
        h0,h1,h2,h3 = thermal_table(decorated,COLD)
        self.base = h1**3*h3
        self.ratio = h0*h2**3/self.base
        if not 0 < self.ratio < F(1,1 << 248):
            raise ValueError("the defect envelope requires the original cold coefficients")
        self.phases = bent_phases()
        self.labels = tuple({phase[side]:i for i,phase in enumerate(self.phases)}
                            for side in (0,1))

    @classmethod
    def from_printed(cls, printed):
        clauses,decorated,coordinates = recover_printed_junctions(printed)
        law = cls(clauses,decorated)
        law.output_coordinates = coordinates
        return law

    def majority(self, raw):
        counts = Counter(self.labels[side].get(project(word)) for word,side in zip(raw,self.shores))
        return next((i for i,count in counts.items() if i is not None and 2*count > self.n), None)

    def edge_score(self,u,v,left,right):
        return power_sum(left,right)

    def core_weight(self, raw):
        """Port-summed word weight relative to one oriented optimal word."""
        counts = Counter(abs(self.edge_score(u,v,raw[u],raw[v])) for u,v,_,_ in self.edges)
        return prod(relative_edge(self.ratio,b)**k for b,k in counts.items())

    def component_term(self, phase, vertices, words):
        """One named assignment in the normalized component activity, before its 2^-|C| factor."""
        if 2*len(vertices) > self.n or any(
            project(word) == phase[self.shores[v]] for v,word in zip(vertices,words)
        ):
            return F(0)
        values = dict(zip(vertices,words))
        counts = Counter()
        for u in vertices:
            for v in self.neighbors[u]:
                if v in values and v < u:
                    continue
                outside = values.get(v,phase[self.shores[v]])
                counts[abs(self.edge_score(u,v,values[u],outside))] += 1
        return prod(relative_edge(self.ratio,b)**k for b,k in counts.items())

    def activity(self, phase, component):
        if 2*len(component) > self.n:
            return F(0)
        if len(component) == 1:
            degree = len(self.neighbors[next(iter(component))])
            return sum(comb(32,j)*relative_edge(self.ratio,4*abs(16-j))**degree
                       for j in range(1,32))/2
        vertices = tuple(sorted(component))
        return sum(self.component_term(phase,vertices,words)
                   for words in named_assignments(len(vertices)))/F(1 << len(vertices))

    def label_proposal(self, phase, vertices, rng):
        words = tuple(rng.getrandbits(32) for _ in vertices)
        weight = (1 << (31*len(vertices)))*self.component_term(phase,vertices,words)
        return words, weight

    def gas(self, phase, rng):
        def activity_coin(component):
            return self.label_proposal(phase,tuple(sorted(component)),rng)[1]
        return perfect_gas(self.neighbors,activity_coin,self.component_envelope,rng)

    def fill_chart(self, phase, components, rng):
        raw = [phase[side] ^ (MASK if rng.randrange(2) else 0) for side in self.shores]
        for component in components:
            vertices = tuple(sorted(component))
            while True:
                words,weight = self.label_proposal(phase,vertices,rng)
                if bernoulli(weight/self.component_envelope**len(vertices),rng):
                    for v,word in zip(vertices,words):
                        raw[v] = word
                    break
        return tuple(raw)

    def draw_cores(self, rng):
        while True:
            i = rng.randrange(len(self.phases)+1)
            if i < len(self.phases):
                phase = self.phases[i]
                components = self.gas(phase,rng)
                if 2*sum(map(len,components)) < self.n:
                    return self.fill_chart(phase,components,rng)
            else:
                raw = tuple(rng.getrandbits(32) for _ in range(self.n))
                if self.majority(raw) is not None or rng.getrandbits(340*self.n):
                    continue
                # The independent reference gas supplies 1/Xi for the residual ticket.
                if (bernoulli((1 << (371*self.n))*self.core_weight(raw),rng)
                        and not self.gas(self.phases[0],rng)):
                    return raw

    def draw_sources(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        raw = self.draw_cores(rng)
        word = {abs(v):((value >> i) & 1) ^ (v < 0) for value,block in zip(raw,self.blocks)
                for i,v in enumerate(block)}
        for u,v,p,q in self.edges:
            b = self.edge_score(u,v,raw[u],raw[v])
            for port in (p,q):
                word[abs(port)] = int(sign(port)*b > 0) ^ port_error(self.ratio,abs(b),rng)
        return word

    def sample_exact(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        word = complete_source_word(self.clauses,self.decorated,COLD,self.draw_sources(rng),rng)
        if self.output_coordinates is None:
            return word
        return {abs(v):word[i] ^ (v < 0) for i,v in self.output_coordinates.items()}

    def partition_factors(self, epsilon):
        """Return exact native factors and a positive bracket of ratio at most 1+epsilon."""
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("expected a relative tolerance in (0,1]")
        n,s = self.n,len(self.clauses)
        k64 = self.ratio**192*(1+self.ratio**64)**2
        factors = ((2,s+1+n),(self.base,s//4),(k64,len(self.edges)))
        h = len(self.phases)
        discarded = F(h,1 << (349*n))
        residual = F(1,1 << (340*n))
        if discarded+residual > epsilon/8:
            total = sum(self.core_weight(x) for x in named_assignments(n))/(1 << n)
            return factors,(total,total)
        total_activity = F(n,1 << 5257)
        if total_activity <= epsilon/8:
            return factors,(F(h),h*(1+2*total_activity)+residual)
        budget = 0
        while 16*n*F(1,1 << (26+14*budget)) > epsilon:
            budget += 1
        low,high = partition_bounds(self.neighbors,lambda c:self.activity(self.phases[0],c),budget)
        return factors,(max(F(h),h*low-discarded),h*high+residual)
