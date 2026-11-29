"""Exact native samples and deterministic relative counts for the nonbipartite Walsh NO family."""

from fractions import Fraction as F
from functools import cache, partial
from itertools import combinations, permutations
from random import SystemRandom

import networkx as nx

from bounded_activity_chart_choice import choose_chart, partition_bounds
from heat_bath_at_biased_equality_junctions import bernoulli
from parity_scores_at_five_row_junctions import COLD, thermal_table
from regular_sector_spectral_sampler import semidefinite
from sampling_the_bipartite_hadamard_source import (
    WALSH, BipartiteHadamardLaw, bent_phases, compressed_walsh_slices,
    named_assignments, named_walsh_frames, opposite_frame, project, starting_frame)
from sampling_the_rank_one_walsh_source import sign


def common_frame(matrix):
    """Find one signed permutation conjugating this symmetric slice to the Walsh matrix."""
    if any(matrix[i][j] != matrix[j][i] for i in range(16) for j in range(16)):
        raise ValueError("odd return does not give a symmetric Walsh congruence")
    first = matrix[0]
    paired = [[matrix[i][j]*first[i]*first[j]*first[0] for j in range(16)] for i in range(16)]
    unit = next((basis for basis in combinations(range(16), 4)
                 if all(paired[i][j] == (-1 if i == j else 1) for i in basis for j in basis)),None)
    if unit is None:
        raise ValueError("the odd-return form has no orthonormal basis")
    frame = [0]*16
    for i,row in enumerate(paired):
        index = sum(1 << pos for pos,j in enumerate(unit) if row[j] < 0)
        frame[index] = first[i]*(i+1)
    if not all(frame) or any(sign(a*b)*matrix[abs(a)-1][abs(b)-1] != first[0]*WALSH[i][j]
                             for i,a in enumerate(frame) for j,b in enumerate(frame)):
        raise ValueError("unable to certify the common Walsh frame")
    return tuple(frame)


def frames_from(graph, matrices, root, initial):
    frames = {root:initial}
    for u,v in nx.bfs_edges(graph,root):
        frames[v] = opposite_frame(matrices[u,v],frames[u])
    return frames


def decode_walsh_source(clauses, *, two_sided):
    blocks,graph,twins,matrices,ports = compressed_walsh_slices(clauses)
    n = len(graph)
    if not n or not nx.is_connected(graph) or any(d != 6 for _,d in graph.degree()):
        raise ValueError("expected a connected six-regular base")
    if not semidefinite([[9*n*(i == j)-2*n*int(graph.has_edge(i,j))+12 for j in range(n)]
                         for i in range(n)]):
        raise ValueError("the second adjacency eigenvalue must be at most 9/2")
    if two_sided and not semidefinite([[9*(i == j)+2*int(graph.has_edge(i,j)) for j in range(n)]
                                       for i in range(n)]):
        raise ValueError("the least adjacency eigenvalue must be at least -9/2")
    depth = nx.single_source_shortest_path_length(graph,0)
    odd_edge = next(((u,v) for u,v in ports if (depth[u]-depth[v]) % 2 == 0),None)
    initial = starting_frame(matrices[0,min(graph[0])])
    frames = frames_from(graph,matrices,0,initial)
    if odd_edge is None:
        return named_walsh_frames(blocks,graph,twins,matrices,ports,frames)
    u,v = odd_edge
    matrix = matrices[u,v]
    odd = [[sign(a*b)*matrix[abs(a)-1][abs(b)-1] for b in frames[v]] for a in frames[u]]
    correction = common_frame(odd)
    fixed = tuple(sign(p)*frames[u][abs(p)-1] for p in correction)
    frames = frames_from(graph,matrices,u,fixed)
    return named_walsh_frames(blocks,graph,twins,matrices,ports,frames)


def decode_two_sided(clauses):
    return decode_walsh_source(clauses,two_sided=True)


@cache
def self_dual_orbits():
    phases = {x for x,y in bent_phases() if x == y}
    linear = []
    for axes in permutations([a for a in range(16) if a.bit_count()%2],4):
        if all((a&b).bit_count()%2 == 0 for a,b in combinations(axes,2)):
            values = [0]
            for a in axes:
                values += [v^a for v in values]
            linear.append(values)
    remaining = phases.copy()
    orbits = []
    while remaining:
        first = min(remaining)
        orbit = set()
        for images in linear:
            for a in range(16):
                new = 0
                for i,v in enumerate(images):
                    if ((first >> (2*(v^a))) & 1) ^ ((a&v).bit_count()%2):
                        new |= 3 << (2*i)
                orbit.add(project(new))
        if not orbit <= remaining:
            raise ValueError("an orthogonal Walsh orbit left its phase class")
        remaining -= orbit
        orbits.append(tuple(sorted(orbit)))
    return tuple(orbits)


class TwoSidedHadamardLaw(BipartiteHadamardLaw):
    decoder = staticmethod(decode_two_sided)
    residual_bits = 340

    def __init__(self, clauses, decorated=False):
        self.clauses = tuple(tuple(row) for row in clauses)
        self.decorated = decorated
        self.output_coordinates = None
        self.blocks,self.edges,self.neighbors = self.decoder(self.clauses)
        self.n = len(self.blocks)
        self.shores = (0,)*self.n
        self.orbits = self_dual_orbits()
        self.phases = tuple((x,x) for orbit in self.orbits for x in orbit)
        if len(self.phases) != 20:
            raise ValueError("expected twenty projective self-dual phases")
        self.labels = ({phase[0]:i for i,phase in enumerate(self.phases)},)
        h0,h1,h2,h3 = thermal_table(decorated,COLD)
        self.base = h1**3*h3
        self.ratio = h0*h2**3/self.base
        if not 0 < self.ratio < F(1,1 << 248):
            raise ValueError("expected the original cold coefficient")

    def phase_for(self,first):
        return self.phases[self.labels[0][first]]

    def choose_phase(self,rng):
        activities = [partial(self.activity,self.phase_for(orbit[0])) for orbit in self.orbits]
        sizes = list(map(len,self.orbits))
        group = choose_chart(self.neighbors, [*activities, lambda _: F(0)],
                             sizes+[F(1,1 << (self.residual_bits*self.n))], rng, fast_decay=True)
        if group == len(self.orbits):
            return len(self.phases)
        return sum(sizes[:group])+rng.randrange(sizes[group])

    def draw_cores(self,rng=None):
        rng = SystemRandom() if rng is None else rng
        while True:
            choice = self.choose_phase(rng)
            if choice < len(self.phases):
                phase = self.phases[choice]
                components = self.gas(phase,rng)
                if 2*sum(map(len,components)) < self.n:
                    return self.fill_chart(phase,components,rng)
            else:
                raw = tuple(rng.getrandbits(32) for _ in range(self.n))
                if bernoulli(self.residual_probability(raw),rng):
                    return raw

    def residual_probability(self,raw):
        if self.majority(raw) is not None:
            return F(0)
        return (1 << ((31+self.residual_bits)*self.n))*self.core_weight(raw)

    def partition_factors(self,epsilon):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("expected a positive relative tolerance at most one")
        n, s, h = self.n,len(self.clauses),len(self.phases)
        top = self.ratio**192*(1+self.ratio**64)**2
        factors = ((2,s+1+n),(self.base,s//4),(top,len(self.edges)))
        discarded = F(h,1 << (349*n))
        residual = F(1,1 << (self.residual_bits*n))
        if discarded+residual > epsilon/8:
            result = sum(self.core_weight(raw) for raw in named_assignments(n))/(1 << n)
            return factors,(result,result)
        total_activity = F(n,1 << 5257)
        if total_activity <= epsilon/8:
            return factors,(F(h),h*(1+2*total_activity)+residual)
        budget = 0
        while 16*n*F(1,1 << (90+64*budget)) > epsilon:
            budget += 1
        low = high = F(0)
        for orbit in self.orbits:
            lo,hi = partition_bounds(self.neighbors,partial(self.activity,self.phase_for(orbit[0])),
                                     budget,fast_decay=True)
            low += len(orbit)*lo
            high += len(orbit)*hi
        return factors,(max(F(h),low-discarded),high+residual)
