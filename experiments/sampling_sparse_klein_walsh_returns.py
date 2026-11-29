"""Exact full sampling and relative counting with few disputed four-valued Walsh edges."""

from fractions import Fraction as F
from itertools import combinations
from random import SystemRandom

from bounded_activity_chart_choice import partition_bounds
from heat_bath_at_biased_equality_junctions import bernoulli
from parity_scores_at_five_row_junctions import COLD,thermal_table
from sampling_the_bipartite_hadamard_source import (
    BipartiteHadamardLaw,bent_phases,named_assignments,power_sum,project,relative_edge)
from sampling_walsh_sources_with_two_sheet_twists import (
    IDENTITY,dual_return,minimum_twists_within,permute_raw,recover_edge_frames)
from walsh_transport_on_four_sheet_expanders import draw_omitting_raw_edges,inverse_action


def compose_projectively(left,right):
    result = tuple(right[abs(v)-1]*(1 if v>0 else -1) for v in left)
    return tuple(x*(1 if result[0]>0 else -1) for x in result)


def refine_gauge(neighbors,labels,gauge,misses,lower,gap):
    """Search changed components rooted at known disagreements using the supplied Laplacian gap."""
    if gap<=0:
        raise ValueError("a positive certified base gap is required")
    bound = min(len(gauge),int(F(4*len(misses))/gap))
    seeds = frozenset(v for edge in misses for v in edge)
    incident = [[(w,labels[min(v,w),max(v,w)]) for w in row] for v,row in enumerate(neighbors)]
    best,best_word = len(misses),tuple(gauge)
    stack = [(best_word,frozenset(),seeds,0,best)]
    while stack:
        word,seen,frontier,used,score = stack.pop()
        if score<best:
            best,best_word = score,word
            if best==lower:
                break
        if not frontier or used==bound:
            continue
        v = min(frontier)
        remaining,decided = frontier-{v},seen|{v}
        stack.append((word,decided,remaining,used,score))
        expanded = remaining.union(neighbors[v])-decided
        old = sum((word[v]^word[w])!=c for w,c in incident[v])
        for delta in (1,2,3):
            val = word[v]^delta
            cost = sum((val^word[w])!=c for w,c in incident[v])
            stack.append((word[:v]+(val,)+word[v+1:],decided,expanded,used+1,score+cost-old))
    return best_word


def recover_klein_gauge(neighbors,edges,*,gap=None):
    """Fit the character bits, then recover an exact optimum when a base gap is supplied."""
    elements = [IDENTITY]
    for action in sorted({e[-1] for e in edges}):
        if action in elements:
            continue
        if (len(elements)==4 or compose_projectively(action,action)!=IDENTITY or
            any(compose_projectively(action,g)!=compose_projectively(g,action) for g in elements)):
            raise ValueError("the projective returns exceed a Klein four group")
        elements += [compose_projectively(g,action) for g in elements]
    codes = {g:i for i,g in enumerate(elements)}
    gauge = [0]*len(neighbors)
    minima = []
    for bit in range((len(elements)-1).bit_length()):
        marked = {(min(u,v),max(u,v)) for u,v,_,_,a in edges if (codes[a]>>bit)&1}
        cost,sides = minimum_twists_within(neighbors,marked,len(edges))
        minima.append(cost)
        for v,value in enumerate(sides):
            gauge[v] |= int(value)<<bit
    labelled = {(min(u,v),max(u,v)):codes[a] for u,v,_,_,a in edges}
    misses = tuple((u,v) for u,v,_,_,a in edges if gauge[u]^gauge[v]!=codes[a])
    if len(misses)>sum(minima):
        raise ArithmeticError("the joint gauge exceeded the independent bit costs")
    if gap is not None and len(misses)>max(minima,default=0):
        third = {edge for edge,c in labelled.items() if c in (1,2)}
        extra,_ = minimum_twists_within(neighbors,third,len(misses))
        lower = max(*minima,extra,(sum(minima)+extra+1)//2)
        if len(misses)>lower:
            gauge = refine_gauge(neighbors,labelled,gauge,misses,lower,gap)
            misses = tuple((u,v) for u,v,_,_,a in edges if gauge[u]^gauge[v]!=codes[a])
    return tuple(elements[i] for i in gauge),misses,tuple(minima)


class _FlatCoreReference(BipartiteHadamardLaw):
    """The existing homogeneous raw gas on the certified base, in the fitted coordinates."""

    def __init__(self,law):
        self.n,self.edges,self.neighbors = law.n,law.edges,law.neighbors
        self.shores,self.ratio = law.shores,law.ratio
        self.clauses,self.base = law.clauses,law.base
        self.phases = bent_phases()
        self.labels = tuple({phase[side]:i for i,phase in enumerate(self.phases)} for side in (0,1))

    def restricted_activity(self,phase,component,background,forbidden):
        if component & background:
            return F(0)
        tested = component.intersection(forbidden)
        if not tested:
            return self.activity(phase,component)
        vertices = tuple(sorted(component))
        if len(vertices)==1:
            v, = vertices
            return self.activity(phase,component)-self.component_term(phase,vertices,(forbidden[v],))
        constrained = [(i,forbidden[v]) for i,v in enumerate(vertices) if v in tested]
        total = sum(self.component_term(phase,vertices,words) for words in named_assignments(len(vertices))
                    if all(project(words[i])!=value for i,value in constrained))
        return total/F(1<<len(vertices))


def pinned_chart_bounds(reference,phase,pins,budget,enclose=partition_bounds):
    """Restrict a capped flat chart to projective endpoint values by inclusion-exclusion."""
    equal = frozenset(v for v,x in pins.items() if x==phase[reference.shores[v]])
    other = sorted(set(pins)-equal)
    low = high = F(0)
    for size in range(len(other)+1):
        for subset in combinations(other,size):
            forbidden = {v:pins[v] for v in subset}
            def activity(component):
                return reference.restricted_activity(phase,component,equal,forbidden)
            a,b = enclose(reference.neighbors,activity,budget,fast_decay=True)
            if size%2:
                low -= b
                high -= a
            else:
                low += a
                high += b
    return max(F(0),low),max(F(0),high)


def corrected_chart_bounds(reference,endpoints,alphabet,weight,budget,enclose=partition_bounds):
    low = high = F(0)
    for code in range(len(alphabet)**len(endpoints)):
        pins = {}
        for site in endpoints:
            code,digit = divmod(code,len(alphabet))
            pins[site] = alphabet[digit]
        factor = weight(pins)
        for phase in reference.phases:
            a,b = pinned_chart_bounds(reference,phase,pins,budget,enclose)
            low += factor*a
            high += factor*b
    return low,high


class SparseKleinWalshLaw(BipartiteHadamardLaw):
    """The running time is exponential in the minimum frame disagreement count."""

    def __init__(self,clauses,decorated=False):
        self.clauses = tuple(tuple(row) for row in clauses)
        self.decorated,self.output_coordinates = decorated,None
        self.blocks,recovered,self.shores,graph = recover_edge_frames(self.clauses)
        self.n = len(self.blocks)
        self.neighbors = tuple(tuple(sorted(graph[v])) for v in range(self.n))
        self.edges = tuple(e[:4] for e in recovered)
        gauge,self.disputed = self.fit_gauge(recovered)
        self.to_native = tuple(inverse_action(dual_return(g) if side==0 else g)
                               for side,g in zip(self.shores,gauge))
        self.transport = {(u,v):a for u,v,_,_,a in recovered}
        h0,h1,h2,h3 = thermal_table(decorated,COLD)
        self.base = h1**3*h3
        self.ratio = h0*h2**3/self.base
        if not 0<self.ratio<F(1,1<<248):
            raise ValueError("the flat reference requires the original cold weights")
        self.flat = _FlatCoreReference(self)
        self.floor = relative_edge(self.ratio,0)**len(self.disputed)

    def fit_gauge(self,recovered):
        gauge,disputed,self.bit_minima = recover_klein_gauge(self.neighbors,recovered,gap=F(3,2))
        return gauge,disputed

    def edge_score(self,u,v,left,right):
        return power_sum(left,permute_raw(right,self.transport[u,v]))

    def correction(self,chart,native):
        ratio = F(1)
        for u,v in self.disputed:
            true = abs(self.edge_score(u,v,native[u],native[v]))
            flat = abs(power_sum(chart[u],chart[v]))
            ratio *= relative_edge(self.ratio,true)/relative_edge(self.ratio,flat)
        return ratio

    def draw_cores(self,rng=None):
        rng = SystemRandom() if rng is None else rng
        while True:
            chart = self.flat.draw_cores(rng)
            raw = tuple(permute_raw(x,g) for x,g in zip(chart,self.to_native))
            if bernoulli(self.floor*self.correction(chart,raw),rng):
                return raw

    def sample_with_edge_budget(self,corrected,rng=None):
        """Draw the single fitted-frame proposal with the first corrected disputes restored."""
        if not isinstance(corrected,int) or corrected<0:
            raise ValueError("the number of corrected edge tables must be nonnegative")
        omitted = set(self.disputed[corrected:])
        indices = [i for i,(u,v,_,_) in enumerate(self.edges) if (u,v) in omitted]
        return draw_omitting_raw_edges(self,indices,rng)

    def partition_factors(self,epsilon):
        epsilon = F(epsilon)
        if not 0<epsilon<=1:
            raise ValueError("expected a relative tolerance in (0,1]")
        n,s = self.n,len(self.clauses)
        top = self.ratio**192*(1+self.ratio**64)**2
        factors = ((2,s+1+n),(self.base,s//4),(top,len(self.edges)))
        endpoints = sorted({v for edge in self.disputed for v in edge})
        if not endpoints:
            return self.flat.partition_factors(epsilon)
        lost = (F(448,1<<(349*n))+F(1,1<<(340*n)))/self.floor
        if lost>epsilon*448*self.floor/32:
            z = sum(self.core_weight(raw) for raw in named_assignments(n))/(1<<n)
            return factors,(z,z)
        terms = 448*(1<<(32*len(endpoints)))
        budget = 0
        while 64*n*terms*F(1,1<<(90+64*budget))>epsilon*self.floor**2:
            budget += 1
        def endpoint_weight(pins):
            true = {v:permute_raw(x,self.to_native[v]) for v,x in pins.items()}
            return self.correction(pins,true)
        low,high = corrected_chart_bounds(self.flat,endpoints,range(1<<31),endpoint_weight,budget)
        lower = max(448*self.floor,low-lost)
        upper = high+lost
        if upper>(1+epsilon)*lower:
            raise ArithmeticError("the marked-site partition enclosure exceeded its requested width")
        return factors,(lower,upper)
