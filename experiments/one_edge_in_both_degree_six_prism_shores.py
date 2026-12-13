"""A single two-name XOR which reads an adjacent pair in each recovered unit graph."""

from dataclasses import dataclass
from fractions import Fraction as F

import networkx as nx

from bipartite_counts_from_two_ground_shores_of_a_measured_prism import numbered, recover, schedule
from disjoint_name_pairs_at_the_original_planar_sat_floor import physical_port_equations
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from parity_of_correlated_occupations_on_a_numbered_prism import ParityReference


LOW=F(1,17)
HIGH=F(2,3)
MID=(LOW+HIGH)/2
RADIUS=(HIGH-LOW)/2


def low_marker():
    return nx.Graph([(0,1)]+[(int(i>=7),i) for i in range(2,12)])


def endpoint_type(graph,marks):
    if len(marks)!=2 or not graph.has_edge(*sorted(marks)):
        raise ValueError("read two adjacent occupations")
    outside=[set(graph[v])-marks for v in marks]
    if not any(outside):
        return HIGH
    if all(len(part)==5 and all(set(graph[v])<=marks for v in part) for part in outside):
        return LOW
    return None


def radius_forecast(model, pair):
    if len(pair)!=2 or pair[0]==pair[1]:
        raise ValueError("two distinct names required")
    if model.fiber.logical_count**2 * model.law.q >= F(1,102):
        raise ValueError("insufficient precision for the endpoint decision")
    labels=[]
    for shore,(marks,b,_) in zip(model.shores,model.inspect(pair,price=False),strict=True):
        if b or not marks:
            raise ValueError("need primary support and zero offset on every ground shore")
        labels.append(endpoint_type(shore.graph,marks))
    for extreme in (LOW,HIGH):
        if all(label==extreme for label in labels):
            return extreme
    return MID


def draw_pair(model,pins,pair,rng):
    """Test fairness within each logical fiber, including fibers above the ground."""
    if not set(pair).isdisjoint(pins) or any(not set(pair).isdisjoint(p) for p,b in model.observed):
        raise ValueError("the readout must avoid every pin and measurement")
    p=radius_forecast(model,pair)
    first=NamedParityFiber(model.native,model.ref,model.observed+(((pair[0],),0),))
    if first.logical!=model.fiber.logical or 2*first.lift_count!=model.fiber.lift_count:
        raise ValueError("the first name is not a free fair bit at fixed logical spins")
    return pair_draw(p,model.fiber.logical_count,rng)


def sample_at_radius(printed,pins,observations,pair,rng,*,weight=None):
    model=ParityReference(NumberedCyclicSAT(printed),pins,observations,weight=weight)
    return draw_pair(model,pins,pair,rng)


def pair_draw(p,population,rng):
    """A bounded number of fair bits even at the closed endpoint."""
    bits=population.bit_length()+7
    first=rng.getrandbits(1)
    threshold=(p.numerator << bits)//p.denominator
    return first,first^int(rng.getrandbits(bits)<threshold)


@dataclass
class TwoEdges:
    prism: object
    checks: tuple
    taps: tuple
    sources: int
    services: int

    @property
    def job(self):
        return self

    @property
    def common(self):
        return 3**(self.prism.number_of_edges()-self.sources-self.services)

    def physical(self,case):
        equations=list(physical_port_equations(case,self.checks))
        dangling=[]
        phase=0
        for v in self.taps:
            names,offset=physical_spin_check(case,(v,),0)
            phase^=offset
            assert len(names)==30
            equations.extend(((names[i],names[i+1]),0) for i in range(0,28,2))
            dangling.append(names[-2:])
        equations.extend(((a[1],b[0]),phase if j==0 else 0)
                         for j,(a,b) in enumerate(zip(dangling,dangling[1:])))
        pair=(dangling[0][0],dangling[-1][1])
        assert len(set(pair).union(*(p for p,b in equations)))==2*(len(equations)+1)
        return tuple(equations),pair


def two_layers(first,second,*,side=None,services=None,sources=None):
    """Reserve vertices 0 and 1 on each layer as the two endpoints of an actual edge."""
    graphs=(first,second)
    for g in graphs:
        if (g.is_directed() or g.is_multigraph() or nx.number_of_selfloops(g) or
                set(g)!=set(range(len(g))) or not g.has_edge(0,1) or any(d>6 for v,d in g.degree())):
            raise ValueError("simple numbered graphs of maximum degree six with edge 01 required")
    T=max(g.number_of_edges() for g in graphs)
    if services is not None:
        if type(services) is not int or services<T:
            raise ValueError("insufficient edge service budget")
        T=services
    contacts=[]
    sizes=[]
    for g in graphs:
        service=list(g.edges())+[(0,1)]*(T-g.number_of_edges())
        degree=[0]*len(g)
        for u,v in service:
            degree[u]+=1
            degree[v]+=1
        sizes.append([max(1,d-2) for d in degree])
        contacts.append(service)
    S=max(map(sum,sizes))
    if sources is not None:
        if type(sources) is not int or sources<S:
            raise ValueError("insufficient source budget after edge padding")
        S=sources
    minimum=max(4,2*((S+T+5)//6))
    if side is None:
        side=minimum
    if side<minimum or side%2:
        raise ValueError("need an even ladder of sufficient size")
    prism=nx.circular_ladder_graph(side)
    order=list(prism.edges())
    color=nx.bipartite.color(prism)
    def start(j,layer):
        return len(prism)+12*j+5*(color[order[j][0]]^1^layer)
    checks=[(start(j,0)+6,start(j,1)+6,0) for j in range(S)]
    taps=[]
    for layer,lengths in enumerate(sizes):
        lengths[0]+=S-sum(lengths)
        next_free=2
        tokens=[]
        for v,d in enumerate(lengths):
            chain=[v] if v<2 else []
            chain+=list(range(next_free,next_free+d-len(chain)))
            next_free+=d-int(v<2)
            slots=[]
            for j in chain:
                p=start(j,layer)
                row=[(p+2,0),(p+3,1),(p+4,1)]
                if slots:
                    a,x=slots.pop()
                    b,y=row.pop()
                    checks.append((a,b,x^y))
                slots.extend(row)
            assert len(slots)==d+2
            if v<2:
                taps.append(start(v,layer)+5)
            tokens.append(slots)
        assert next_free==S
        for j,(u,v) in enumerate(contacts[layer],S):
            p=start(j,layer)
            for w,t in ((u,p+5),(v,p+6)):
                a,x=tokens[w].pop()
                checks.append((a,t,x))
    assert len({v for a,b,t in checks for v in (a,b)}|set(taps))==2*len(checks)+4
    return TwoEdges(prism,tuple(checks),tuple(taps),S,T)


def comparison(g,copies,power,*,side=None):
    """Exact equal anchor factors 3·1088 on both sides, also at nonbipartite inputs."""
    if not g or not 1<=power<=copies*len(g) or copies<1:
        raise ValueError("bad graph, copy count or threshold")
    first=nx.disjoint_union_all([nx.path_graph(2),low_marker()]+[g]*copies)
    second=nx.disjoint_union_all([low_marker(),nx.path_graph(2),nx.empty_graph(power)])
    return two_layers(first,second,side=side)


def approximate_count(g,sampler,relative,failure,slack,rng,*,decorated=False):
    """Assume fresh two-name draws at TV error ≤31/102−slack on every comparison."""
    if not len(g):
        return F(1)
    if not 0<slack<=RADIUS:
        raise ValueError("need positive slack at most 31/102")
    b,r,trials=schedule(len(g),relative,failure,F(slack))
    def answer(j):
        job=comparison(g,r,j)
        if len(job.prism)<4*b:
            job=comparison(g,r,j,side=2*b)
        data=numbered(job,rng,decorated)
        hits=0
        for _ in range(trials):
            u,v=sampler(*data)
            hits+=u^v
        return F(hits,trials)>MID
    return recover(len(g),r,answer)
