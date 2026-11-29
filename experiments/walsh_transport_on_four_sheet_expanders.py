"""Four-sheet Ramanujan layouts, exact orbit certificates, and fixed-phase native sampling."""

from fractions import Fraction as F
from math import isqrt,prod
from random import SystemRandom

import networkx as nx

from heat_bath_at_biased_equality_junctions import bernoulli
from parity_scores_at_five_row_junctions import COLD,thermal_table
from recovering_signed_five_row_paths import recover_printed_junctions
from regular_sector_spectral_sampler import semidefinite
from sampling_the_bipartite_hadamard_source import bent_phases,power_sum,project,relative_edge
from sampling_walsh_sources_with_two_sheet_twists import (
    dual_return,permute_raw,recover_edge_frames,transported_walsh_source)
from self_dual_phases_on_two_sided_walsh_expanders import TwoSidedHadamardLaw


def bit_permutation(order):
    return tuple(sum(((word>>j)&1)<<i for i,j in enumerate(order)) for word in range(16))


def klein_actions(with_fixed=False):
    first = (bit_permutation((2,3,0,1)) if with_fixed else
             tuple(x^(15 if x.bit_count()%2 else 0) for x in range(16)))
    second = bit_permutation((1,0,3,2))
    return tuple(range(16)),first,second,tuple(first[i] for i in second)


def projective_matrix(entries,q):
    values = tuple(x%q for x in entries)
    scale = pow(next(x for x in values if x),-1,q)
    return tuple((scale*x)%q for x in values)


def multiply(left,right,q):
    a,b,c,d = left
    e,f,g,h = right
    return projective_matrix((a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h),q)


class LPSKleinCover:
    """Quotient of the right Cayley graph X^(5,q) by a free left Klein four."""

    def __init__(self,q):
        if q<17 or q%40!=17 or any(q%d==0 for d in range(2,isqrt(q)+1)):
            raise ValueError("use a prime congruent to 17 modulo 40")
        self.prime = q
        root = next(i for i in range(1,q) if i*i%q==q-1)
        self.generators = tuple(projective_matrix((1+root*a,b+root*c,-b+root*c,1-root*a),q)
                                for a,b,c in ((2,0,0),(-2,0,0),(0,2,0),(0,-2,0),(0,0,2),(0,0,-2)))
        identity = (1,0,0,1)
        diag = projective_matrix((1,0,0,-1),q)
        swap = (0,1,1,0)
        self.deck = (identity,diag,swap,multiply(diag,swap,q))
        graph = nx.Graph()
        voltages = {}
        sheets = {}

        def locate(matrix):
            if matrix not in sheets:
                orbit = [multiply(d,matrix,q) for d in self.deck]
                representative = min(orbit)
                start = orbit.index(representative)
                sheets.update((m,(representative,i^start)) for i,m in enumerate(orbit))
            return sheets[matrix]

        initial,_ = locate(identity)
        reps = [initial]
        indices = {initial:0}
        for u,matrix in enumerate(reps):
            for generator in self.generators:
                rep,code = locate(multiply(matrix,generator,q))
                if rep not in indices:
                    indices[rep] = len(reps)
                    reps.append(rep)
                v = indices[rep]
                edge = tuple(sorted((u,v)))
                if u==v or voltages.setdefault(edge,code)!=code:
                    raise ValueError("the four-sheet quotient has a loop or parallel connectors")
                graph.add_edge(u,v)
        if (4*len(reps)!=q*(q*q-1) or any(d!=6 for _,d in graph.degree()) or
                not nx.is_bipartite(graph)):
            raise ValueError("the Cayley quotient failed its size, degree or bipartition test")
        self.graph,self.voltages,self.representatives = graph,voltages,tuple(reps)

    def source(self,with_fixed=False):
        actions = klein_actions(with_fixed)
        return transported_walsh_source(self.graph,{e:actions[c] for e,c in self.voltages.items()})


def orbit_tables(actions):
    """Canonical restriction of the ordered edge actions to each bent-label orbit."""
    labels = {b for _,b in bent_phases()}
    maps = [{b:project(permute_raw(b,action)) for b in labels} for action in actions]
    if any(set(table.values())!=labels for table in maps):
        raise ValueError("a return fails to preserve the projective bent labels")
    unseen = set(labels)
    while unseen:
        first = min(unseen)
        ordered = [first]
        index = {first:0}
        for b in ordered:
            for table in maps:
                dest = table[b]
                if dest not in index:
                    index[dest] = len(ordered)
                    ordered.append(dest)
        unseen.difference_update(ordered)
        yield tuple(ordered),tuple(tuple(index[table[b]] for b in ordered) for table in maps)


class WalshOrbitCertificate:
    """Read signed rows in their received coordinates and certify orbital adjacency gaps."""

    def __init__(self,clauses):
        self.blocks,self.edges,self.shores,self.graph = recover_edge_frames(clauses)
        self.actions = tuple(sorted({action for *_,action in self.edges}))
        indices = {action:i for i,action in enumerate(self.actions)}
        self.edge_indices = tuple((u,v,indices[action]) for u,v,_,_,action in self.edges)
        self.orbits = tuple(orbit_tables(self.actions))
        self.fixed = frozenset(labels[0] for labels,_ in self.orbits if len(labels)==1)

    @classmethod
    def from_printed(cls,printed):
        clauses,_,_ = recover_printed_junctions(printed)
        return cls(clauses)

    def certify_gap(self,ceiling=F(9,2)):
        """Exact test on each distinct cover, including a base-size cover for a fixed label."""
        ceiling = F(ceiling)
        if not 0<=ceiling<6:
            raise ValueError("use a nonnegative upper bound below degree six")
        shapes = {restricted for _,restricted in self.orbits}
        num,den = ceiling.as_integer_ratio()
        for tables in shapes:
            width = len(tables[0])
            size = len(self.graph)*width
            matrix = [[6*den+int(i==j)*size*num for j in range(size)] for i in range(size)]
            for u,v,action in self.edge_indices:
                for right,left in enumerate(tables[action]):
                    i,j = u*width+left,v*width+right
                    matrix[i][j] -= size*den
                    matrix[j][i] -= size*den
            if not semidefinite(matrix):
                raise ValueError("an orbit cover exceeds the supplied adjacency ceiling")
        return len(shapes)

    def minimum_bad_bound(self,ceiling=F(9,2)):
        if self.fixed:
            return F(0)
        self.certify_gap(ceiling)
        width = min(len(labels) for labels,_ in self.orbits)
        return (6-F(ceiling))*len(self.graph)*(width-1)/(2*width)


def inverse_action(action):
    inverse = [0]*len(action)
    for i,v in enumerate(action,1):
        inverse[abs(v)-1] = i if v>0 else -i
    return tuple(inverse)


def separating_probe(native,chart):
    """Find twin half-sums giving signed scores two and zero, or certify equality up to sign."""
    for transpose in (False,True):
        left = tuple(zip(*native)) if transpose else native
        right = tuple(zip(*chart)) if transpose else chart
        for i,(row,alternative) in enumerate(zip(left,right)):
            for j in range(1,len(row)):
                if row[0]*alternative[0]==row[j]*alternative[j]:
                    continue
                one = tuple(int(k==i) for k in range(len(left)))
                two = tuple(row[0]*int(k==0)+row[j]*int(k==j) for k in range(len(row)))
                return (two,one) if transpose else (one,two)
    return None


def draw_omitting_raw_edges(law,edge_indices,rng=None):
    """Draw the full proposal that replaces the specified raw edge factors by one."""
    indices = tuple(edge_indices)
    if len(set(indices))!=len(indices) or any(not 0<=i<len(law.edges) for i in indices):
        raise ValueError("expected distinct recovered edge indices")
    rng = SystemRandom() if rng is None else rng
    edges = [law.edges[i][:2] for i in indices]
    names = {}
    for u in {v for edge in edges for v in edge}:
        if law.output_coordinates is None:
            names[u] = law.blocks[u]
        else:
            names[u] = tuple((1 if v>0 else -1)*law.output_coordinates[abs(v)] for v in law.blocks[u])
    floor = relative_edge(law.ratio,0)**len(edges)
    while True:
        word = law.sample_exact(rng)
        raw = {u:sum((word[abs(v)]^(v<0))<<i for i,v in enumerate(block)) for u,block in names.items()}
        weight = prod(relative_edge(law.ratio,abs(law.edge_score(u,v,raw[u],raw[v]))) for u,v in edges)
        if bernoulli(floor/weight,rng):
            return word


class FixedOrbitWalshLaw(TwoSidedHadamardLaw):
    """Full microscopic law when all orbit covers expand and a common phase exists."""

    def __init__(self,clauses,decorated=False):
        self.clauses = tuple(tuple(row) for row in clauses)
        self.decorated = decorated
        self.output_coordinates = None
        certificate = WalshOrbitCertificate(self.clauses)
        if not certificate.fixed:
            raise ValueError("no common bent phase exists")
        certificate.certify_gap()
        self.blocks,self.shores = certificate.blocks,certificate.shores
        self.n = len(self.blocks)
        self.neighbors = tuple(tuple(sorted(certificate.graph[v])) for v in range(self.n))
        self.phases = tuple((a,b) for a,b in bent_phases() if b in certificate.fixed)
        self.orbits = tuple((a,) for a,_ in self.phases)
        self.labels = tuple({phase[side]:i for i,phase in enumerate(self.phases)} for side in (0,1))
        self.edges = tuple((u,v,p,q) for u,v,p,q,_ in certificate.edges)
        reverse = {action:dual_return(inverse_action(action)) for action in certificate.actions}
        self.transport = {}
        for u,v,_,_,action in certificate.edges:
            self.transport[u,v] = action
            self.transport[v,u] = reverse[action]
        h0,h1,h2,h3 = thermal_table(decorated,COLD)
        self.base = h1**3*h3
        self.ratio = h0*h2**3/self.base
        if not 0<self.ratio<F(1,1<<248):
            raise ValueError("the defect estimate requires the original cold weights")

    def edge_score(self,u,v,left,right):
        return power_sum(left,permute_raw(right,self.transport[u,v]))

    def sample_omitting(self,edge_indices,rng=None):
        return draw_omitting_raw_edges(self,edge_indices,rng)
