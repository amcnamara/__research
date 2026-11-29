"""Recover two-sheet Walsh frames and sample the original cold base variables."""

from fractions import Fraction as F

import networkx as nx

from affordable_source_cuts_on_walsh_expanders import edge_clauses, edges_of
from budgeted_cuts_on_euler_clause_orders import certified_visits
from parity_scores_at_five_row_junctions import COLD, thermal_table
from rare_cut_search_for_walsh_phases import minimum_within
from regular_sector_spectral_sampler import semidefinite
from sampling_the_bipartite_hadamard_source import (
    WALSH, bent_phases, compressed_walsh_slices, named_walsh_blocks, power_sum, project, relative_edge,
    starting_frame)
from sampling_the_rank_one_walsh_source import sign
from self_dual_phases_on_two_sided_walsh_expanders import TwoSidedHadamardLaw, frames_from
from walsh_sampling_with_a_rare_maximum_cut import BACKGROUND, AlternatingChart, UpperGapHadamardLaw


IDENTITY = tuple(range(1,17))


def two_sheet_source(graph,twisted,permutation):
    """Print the original proper clauses with the selected orthogonal twists on their ports."""
    permutation = tuple(permutation)
    if (sorted(permutation)!=list(range(16)) or any(permutation[permutation[i]]!=i for i in range(16))
        or any(((permutation[i]&permutation[j]).bit_count()^(i&j).bit_count())&1
               for i in range(16) for j in range(16))):
        raise ValueError("the twist must be an involutive dot-product preserving permutation")
    twisted = {tuple(sorted(edge)) for edge in twisted}
    return transported_walsh_source(graph,{edge:permutation for edge in twisted})


def transported_walsh_source(graph,actions):
    """Print independently specified orthogonal transports on edges oriented by vertex order."""
    actions = {edge:tuple(perm) for edge,perm in actions.items()}
    edges = edges_of(graph)
    if not set(actions).issubset(edges):
        raise ValueError("a marked connector is absent from the base")
    for perm in set(actions.values()):
        if (sorted(perm)!=list(range(16)) or any(((perm[i]&perm[j]).bit_count()^(i&j).bit_count())&1
                                                 for i in range(16) for j in range(16))):
            raise ValueError("each edge action must preserve the binary dot product")
    rows = []
    for k,(u,v) in enumerate(edges):
        permutation = actions.get((u,v))
        for a,b,c in edge_clauses(len(graph),k,u,v,True):
            if permutation is not None:
                coord,twin = divmod(abs(b)-32*v-1,2)
                b = sign(b)*(32*v+2*permutation[coord]+twin+1)
            rows.append((a,b,c))
    return rows


def signed_coordinates(matrix):
    """Read a signed permutation from an integer matrix scaled by sixteen."""
    action = []
    for row in matrix:
        nonzero = [(i,x) for i,x in enumerate(row) if x]
        if len(nonzero)!=1 or abs(nonzero[0][1])!=16:
            raise ValueError("a Walsh frame return is not a signed coordinate permutation")
        i,x = nonzero[0]
        action.append(sign(x)*(i+1))
    if sorted(map(abs,action))!=list(IDENTITY):
        raise ValueError("inconsistent frame columns")
    return tuple(action)


def permute_raw(raw,action):
    """Apply a signed Walsh-coordinate permutation to both named bits of each twin pair."""
    return sum((((raw >> (2*(abs(v)-1))) & 3) ^ (3 if v<0 else 0)) << (2*i)
               for i,v in enumerate(action))


def walsh_return(matrix):
    return signed_coordinates([[sum(a*b for a,b in zip(row,col)) for col in zip(*matrix)]
                               for row in WALSH])


def dual_return(right):
    # H T H / 16, with T acting on its right input by a row permutation.
    moved = [tuple(sign(i)*x for x in WALSH[abs(i)-1]) for i in right]
    return walsh_return(moved)


def signed_ceiling(graph,twisted,bound):
    n = len(graph)
    top,den = F(bound).as_integer_ratio()
    return semidefinite([[top*int(i==j) - den*int(graph.has_edge(i,j))*(
        -1 if (min(i,j),max(i,j)) in twisted else 1) for j in range(n)] for i in range(n)])


def recover_edge_frames(clauses):
    """Recover signed names and every projective Walsh return in one spanning-tree gauge."""
    blocks,graph,twins,matrices,ports = compressed_walsh_slices(clauses)
    certified_visits(graph)
    if not nx.is_bipartite(graph):
        raise ValueError("alternating edge transport requires a bipartite base")
    distances = nx.single_source_shortest_path_length(graph,0)
    shores = tuple(distances[i]%2 for i in range(len(graph)))
    start = starting_frame(matrices[0,min(graph[0])])
    frames = frames_from(graph,matrices,0,start)
    edges = []
    for (u,v),(p,q) in ports.items():
        if shores[u]:
            u,v = v,u
        received = matrices[u,v]
        matrix = tuple(tuple(sign(a*b)*received[abs(a)-1][abs(b)-1] for b in frames[v])
                       for a in frames[u])
        action = walsh_return(matrix)
        scalar = sign(action[0])
        action = tuple(scalar*i for i in action)
        edges.append((u,v,p*scalar,q*scalar,action))
    named = named_walsh_blocks(blocks,twins,frames)
    return named,tuple(edges),shores,graph


def recover_frames(clauses):
    named,recovered,shores,graph = recover_edge_frames(clauses)
    right = None
    twisted = set()
    edges = []
    for u,v,p,q,action in recovered:
        if action!=IDENTITY:
            if right is not None and right!=action:
                raise ValueError("the closed paths generate more than one nonidentity frame return")
            right = action
            twisted.add((min(u,v),max(u,v)))
        edges.append((u,v,p,q))
    right = IDENTITY if right is None else right
    if tuple(sign(a)*right[abs(a)-1] for a in right)!=IDENTITY:
        raise ValueError("the common signed return must be an involution")
    actions = (dual_return(right),right)
    return named,tuple(edges),shores,graph,frozenset(twisted),actions


def minimum_twists_within(neighbors,twisted,budget):
    """A length-two cut path charges one miss exactly when an equality is violated."""
    graph = [[] for _ in neighbors]
    for u,row in enumerate(neighbors):
        for v in row:
            if v <= u:
                continue
            if (u,v) in twisted:
                graph[u].append(v)
                graph[v].append(u)
            else:
                aux = len(graph)
                graph.append([u,v])
                graph[u].append(aux)
                graph[v].append(aux)
    found = minimum_within(graph,budget)
    if found is None:
        return None
    cost,sides = found
    return cost,sides[:len(neighbors)]


class TwistedAlternatingChart(AlternatingChart):
    """Apply a minimizing sheet gauge to both the proxy factors and its returned raw bits."""

    def __init__(self,law,switches):
        self.n,self.edges,self.neighbors,self.ratio = law.n,law.edges,law.neighbors,law.ratio
        self.shores,self.actions,self.switches = law.shores,law.actions,tuple(switches)
        self.internal = frozenset((min(u,v),max(u,v)) for u,v,_,_ in self.edges
                                  if (switches[u]^switches[v]) != ((min(u,v),max(u,v)) in law.twisted))

    def edge_score(self,u,v,left,right):
        if (min(u,v),max(u,v)) in self.internal:
            right = permute_raw(right,self.actions[self.shores[v]])
        return power_sum(left,right)

    def singleton_profile(self,phase,v):
        within = sum((min(u,v),max(u,v)) in self.internal for u in self.neighbors[v])
        side = self.shores[v]
        preferred = phase[side]
        return within,(preferred^permute_raw(preferred,self.actions[side])).bit_count()

    def internal_ratio(self,phase):
        magnitude = abs(power_sum(phase[0],permute_raw(phase[1],self.actions[1])))
        return relative_edge(self.ratio,magnitude)/BACKGROUND

    def original_coordinates(self,raw):
        return tuple(permute_raw(x,self.actions[side]) if switch else x
                     for x,side,switch in zip(raw,self.shores,self.switches))

    def fill_chart(self,phase,components,rng):
        return self.original_coordinates(super().fill_chart(phase,components,rng))


class TwistedWalshLaw(UpperGapHadamardLaw):
    """Sample recovered base variables, including noninvariant phases when a lift has a small gap."""

    def __init__(self,clauses,decorated=False):
        self.clauses = tuple(tuple(row) for row in clauses)
        self.decorated = decorated
        self.output_coordinates = None
        self.blocks,self.edges,self.shores,g,self.twisted,self.actions = recover_frames(self.clauses)
        self.n = len(g)
        self.neighbors = tuple(tuple(sorted(g[v])) for v in range(self.n))
        h0,h1,h2,h3 = thermal_table(decorated,COLD)
        self.base = h1**3*h3
        self.ratio = h0*h2**3/self.base
        if not 0 < self.ratio < F(1,1<<248):
            raise ValueError("the phase bounds require the original cold coefficients")
        self.phases = tuple((a,b) for a,b in bent_phases()
                            if project(permute_raw(a,self.actions[0]))==a)
        if not self.phases or any(project(permute_raw(b,self.actions[1]))!=b for _,b in self.phases):
            raise ValueError("the two shores must share a nonempty invariant bent phase class")
        self.labels = tuple({pair[side]:i for i,pair in enumerate(self.phases)} for side in (0,1))
        self.orbits = tuple((a,) for a,_ in self.phases)
        if not self.twisted or signed_ceiling(g,self.twisted,F(9,2)):
            self.residual_bits = 340
        elif signed_ceiling(g,self.twisted,F(23,4)):
            self.residual_bits = 30
        else:
            self.residual_bits = 154
        self.use_cut = self.residual_bits == 154
        if self.use_cut:
            self.alternating = tuple(phase for phase in bent_phases() if phase[0] not in self.labels[0])

    def edge_score(self,u,v,left,right):
        if (min(u,v),max(u,v)) in self.twisted:
            right = permute_raw(right,self.actions[self.shores[v]])
        return power_sum(left,right)

    def find_cut(self,budget):
        return minimum_twists_within(self.neighbors,self.twisted,budget)

    def alternating_chart(self,sides):
        return TwistedAlternatingChart(self,sides)

    def draw_cores(self,rng=None):
        if self.use_cut:
            return super().draw_cores(rng)
        return TwoSidedHadamardLaw.draw_cores(self,rng)

    def residual_probability(self,raw):
        if self.use_cut:
            return super().residual_probability(raw)
        return TwoSidedHadamardLaw.residual_probability(self,raw)

    def partition_factors(self,epsilon):
        if self.use_cut:
            return super().partition_factors(epsilon)
        return TwoSidedHadamardLaw.partition_factors(self,epsilon)
