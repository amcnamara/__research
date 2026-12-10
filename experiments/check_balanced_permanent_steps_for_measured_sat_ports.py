"""Check weighted permanent phases, exact transition laws, and growing received service diagrams."""

from collections import Counter
from fractions import Fraction
from itertools import combinations,permutations,product
from math import factorial,prod
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_perfect_matchings_from_received_prism_ports import logical_ports
from perfect_matchings_in_received_exact_one_prism_ports import (
    CountPermanent, MatchingShore, exact_permanent, has_matching,
)
from weighted_permanent_for_measured_prism_ports import (
    activity, annealed_permanent, cooling_schedule, holes, mixed_state, proposal, update_phase,
)


def exact_law(edges):
    n=len(edges)
    full=tuple(permutations(range(n)))
    near={p[:i]+(-1,)+p[i+1:] for p in full for i in range(n)}
    masses={}
    for p in (*full,*near):
        masses[p]=prod(edges[i][j] for i,j in enumerate(p) if j>=0)
    z=sum(masses[p] for p in full)
    minor=Counter()
    for p in near:
        minor[holes(p)]+=masses[p]
    return masses,z,{h:Fraction(z,v) for h,v in minor.items()}


def chains():
    cases=[((2,3),(0,5)),((1,2,0),(0,3,1),(1,0,4)),((0,1,1),(1,0,1),(1,1,0))]
    phases=transitions=0
    for matrix in cases:
        n=len(matrix)
        maximum,_,schedule=cooling_schedule(matrix,Fraction(1,10))
        edges=[[maximum]*n for _ in range(n)]
        weights={(i,j):n*maximum for i in range(n) for j in range(n)}
        initial=factorial(n)*maximum**n
        predicted=initial
        for index,(i,j,w) in enumerate(schedule):
            raw,z,ideal=exact_law(edges)
            assert z==predicted
            assert all(ideal[k]/2<=weights[k]<=2*ideal[k] for k in ideal)
            masses={p:activity(p,edges,weights) for p in raw}
            counts=Counter()
            for p,v in masses.items():
                counts[holes(p)]+=v
            used=sum(v for p,v in masses.items() if holes(p) is None and p[i]==j)
            if index%11==0:
                steps={}
                for p,v in masses.items():
                    row=Counter({p:Fraction(1,2)})
                    for a,b in product(range(n),repeat=2):
                        target=proposal(p,a,b)
                        acceptance=min(1,Fraction(masses[target],v))
                        row[target]+=Fraction(acceptance,2*n*n)
                        row[p]+=Fraction(1-acceptance,2*n*n)
                    assert sum(row.values())==1
                    steps[p]=row
                for p,row in steps.items():
                    for other,prob in row.items():
                        assert masses[p]*prob==masses[other]*steps[other][p]
                        transitions+=1
                assert mixed_state(edges,weights,100,Random(index)) in masses
            ratio,weights=update_phase(weights,counts,used,Fraction(w,edges[i][j]))
            assert weights==ideal
            predicted*=ratio
            edges[i][j]=w
            phases+=1
        assert exact_permanent(edges)==predicted
        original=exact_permanent(matrix)
        assert original<=predicted<=original+Fraction(1,160)
    const=tuple((2,)*17 for _ in range(17))
    assert annealed_permanent(const,Fraction(1,10),Fraction(1,100),Random(3))==factorial(17)*2**17
    assert CountPermanent(None,125,Fraction(1,100),Random(9))(const)==factorial(17)*2**17
    print("exact cooling updates, microscopic detailed-balance transitions, actual side-17 uniform backend",
          phases,transitions,factorial(17)*2**17,flush=True)


def matching_law(matrix,count):
    """Independently enumerate the output distribution of the displayed minor self-reduction."""
    if not matrix:
        return {():Fraction(1)}
    opts=[]
    for j,w in enumerate(matrix[0]):
        minor=tuple(row[:j]+row[j+1:] for row in matrix[1:])
        if w and has_matching(minor):
            opts.append((j,w*count(minor),minor))
    norm=sum(w for _,w,_ in opts)
    return {(j,)+tuple(x+int(x>=j) for x in sub):w*p/norm
            for j,w,m in opts for sub,p in matching_law(m,count).items()}


def approximation():
    rng=Random(1003)
    largest=Fraction(0)
    trials=0
    for n in (2,3,4,5):
        for _ in range(15):
            matrix=tuple(tuple(rng.randrange(4) for _ in range(n)) for _ in range(n))
            if not has_matching(matrix):
                continue
            def biased(minor,relative,failure,rng):
                return exact_permanent(minor)*(1+(1 if sum(map(sum,minor))%2 else -1)*relative)
            count=CountPermanent(biased,n,Fraction(1,10000),rng)
            output=matching_law(matrix,count)
            z=exact_permanent(matrix)
            truth={p:Fraction(prod(matrix[i][j] for i,j in enumerate(p)),z)
                   for p in permutations(range(n))}
            tv=sum(abs(output.get(p,0)-f) for p,f in truth.items())/2
            assert tv<Fraction(1,10000) and sum(output.values())==1
            largest=max(largest,tv)
            trials+=1
    print("adversarial valid minor approximations, positive matrices, maximum joint TV",trials,float(largest))


def torus(width):
    g=nx.Graph()
    def v(x,y,k):
        return 4*((x%width)*width+y%width)+k
    for x,y in product(range(width),repeat=2):
        for k in range(4):
            g.add_edge(v(x,y,k),v(x,y,(k+1)%4))
        g.add_edge(v(x,y,0),v(x-1,y,2))
        g.add_edge(v(x,y,1),v(x,y+1,3))
    return g


def typed_shore(graph,**kwargs):
    side=max(4,2*((len(graph)+5)//6))
    prism=nx.circular_ladder_graph(side)
    color=nx.bipartite.color(prism)
    old=sum(color[v]<<v for v in prism)
    checks,_=logical_ports(prism,graph,**kwargs)
    rows=[(0,1<<u|1<<v,b) for u,v,b in checks]
    return MatchingShore(SimpleNamespace(n=len(prism),ends=list(prism.edges())),old,rows)


def growing():
    k33=nx.complete_bipartite_graph(3,3)
    assert [sum(1 for a in combinations(k33.edges,k)
                if len({v for edge in a for v in edge})==2*k) for k in range(4)]==[1,9,18,6]
    for copies in (1,4,16):
        g=nx.disjoint_union_all([k33]*copies)
        shore=typed_shore(g)
        count=CountPermanent(None,1000,Fraction(1,100),Random(2))
        assert len(shore.components)==copies and shore.mass(count)==6**copies * (3**6 if copies==1 else 1)
        assert all(len(c.matrix)==3 for c in shore.components)
    for k in (4,6,8):
        graph=torus(k)
        shore=typed_shore(graph)
        assert set(tuple(sorted(edge)) for edge in shore.graph.edges())==set(tuple(sorted(edge)) for edge in graph.edges())
        assert nx.is_bipartite(graph) and all(d==3 for _,d in graph.degree()) and not nx.check_planarity(graph)[0]
        assert len(shore.components)==1 and len(shore.components[0].matrix)==2*k*k
        print("supported growing cubic service graph, side, row vertices, inferred ports, component side",
              k,len(graph),shore.graph.number_of_edges(),len(shore.components[0].matrix))
    print("independent K3,3 blocks, exact partial rejection rate at 16 copies",Fraction(6,34)**16)


if __name__=="__main__":
    chains()
    approximation()
    growing()
