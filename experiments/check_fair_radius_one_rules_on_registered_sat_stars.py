"""Audit local covariances, signed socket geometry and both original SAT word encodings."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import networkx as nx

from check_fair_pair_packing_on_the_registered_sat_socket_geometry import cost
from check_gaussian_witnesses_on_signed_ordinary_triples import sqrt_bounds
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import (
    DEGREE, REPAIR, balanced_fallback, conditioned_rate, PRE_JOIN_FRACTION,
)
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from one_shore_majorities_on_numbered_sat_stars import priced_banks
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift, parameters_at_rate


def local_geometry(rows):
    pair_graph = nx.Graph()
    stars = defaultdict(list)
    for p, a, b in rows:
        u, v = abs(a), abs(b)
        if u == v or pair_graph.has_edge(u,v):
            raise ValueError('duplicate exterior edge')
        pair_graph.add_edge(u,v)
        stars[abs(p)].append((p,a,b))
    closed = {v: frozenset({v,*pair_graph[v]}) for v in pair_graph}
    if any(closed[u] & closed[v] != {u,v} for u,v in pair_graph.edges):
        raise ValueError('an edge has a third shared seed')
    influence = Counter()
    for star in stars.values():
        cone = set()
        if len(star)!=30 or sum(p>0 for p,_,_ in star)!=15:
            raise ValueError('expected balanced native pivot')
        for _,a,b in star:
            row_cone = closed[abs(a)] | closed[abs(b)]
            if not cone.isdisjoint(row_cone):
                raise ValueError('different rows at one pivot share a seed')
            cone.update(row_cone)
        influence.update(cone)
    return pair_graph, stars, influence


def registered_price():
    d, mu, target = DEGREE, cost(15,15), F(45,16)
    assert d==3571320 and 59*(d-1) < 1/REPAIR < (59*(d-1))**2
    rate = conditioned_rate(d, PRE_JOIN_FRACTION)[0]
    lengths = []
    for base,groups in ((2,60),(128,7680),(2**30,60*2**30),(2**300,60*2**300)):
        copies,g,budget = parameters_at_rate(base,d,REPAIR,rate,True,groups)
        assert g>=8 and copies%d==0 and budget>=1
        lengths.append(g)
    lo,hi = sqrt_bounds(d)
    linear = (mu-30/(4*lo), mu-30/(4*hi))
    sharper = (mu*(1-2/lo), mu*(1-2/hi))
    exponent = 2*(sharper[0]-target)**2/(225*d**2)
    assert linear[0]>F(2813151579,10**9) and sharper[0]>F(2814138861,10**9)
    assert exponent>F(187,10**23)
    bias = F(1,3500)
    near_fair = mu*(1-2*(bias+bias**2+(1-bias**2)/lo))
    assert near_fair>target
    crossing = (2*mu/(mu-target))**2
    assert 1487087<crossing<1487088
    assert 2635047<(F(15,2)/(mu-target))**2<2635048
    for i,j in product(range(16),repeat=2):
        assert cost(i,j)>=mu*(1-F(30-i-j,15))
    print('Registered degrees, girth budgets',d,lengths,'mean floors',
          float(linear[0]), float(sharper[0]), 'tail coefficient',float(exponent),
          'near-fair floor',float(near_fair),flush=True)


def table_value(law, seeds):
    order, values = law
    address = sum(seeds[v]<<i for i,v in enumerate(order))
    return values[address]


def walsh(law):
    order, values = law
    transform = list(values)
    for j in range(len(order)):
        step = 1<<j
        for a in range(len(transform)):
            if not a&step:
                x,y = transform[a],transform[a|step]
                transform[a],transform[a|step] = x+y,x-y
    return {frozenset(v for j,v in enumerate(order) if mask>>j&1):F(val,len(values))
            for mask,val in enumerate(transform) if val}


def direct_moment(first, second):
    labels = sorted(set(first[0]) | set(second[0]))
    total = 0
    for bits in product((0,1),repeat=len(labels)):
        seeds = dict(zip(labels,bits))
        total += table_value(first,seeds)*table_value(second,seeds)
    return F(total,1<<len(labels))


def exhaust_shared_projections():
    orders = [(0,1,2),(1,0,3)]
    choices = []
    for order in orders:
        laws = []
        for plus in combinations(range(8),4):
            law = (order,tuple(1 if i in plus else -1 for i in range(8)))
            laws.append((law,walsh(law)))
        choices.append(laws)
    shared_sets = (frozenset((0,)),frozenset((1,)),frozenset((0,1)))
    for (a,wa),(b,wb) in product(*choices):
        shared = sum(wa.get(s,0)*wb.get(s,0) for s in shared_sets)
        assert shared==direct_moment(a,b)
    print('Arbitrary adjacent fair Boolean truth-table pairs',len(choices[0])**2,flush=True)


def balanced_laws(graph,seed):
    rng = Random(seed)
    laws = {}
    for v in sorted(graph):
        order = (v,*sorted(graph[v]))
        values = [-1,1]*(1<<(len(order)-1))
        rng.shuffle(values)
        laws[v] = order, tuple(values)
    return laws


def audit_graph(graph,laws,independent_check=True):
    coefficients = {v:walsh(law) for v,law in laws.items()}
    own = neighbor = double = F(0)
    for v,w in coefficients.items():
        assert frozenset() not in w and sum(x*x for x in w.values())==1
        own += w.get(frozenset([v]),0)**2
        neighbor += sum(w.get(frozenset([u]),0)**2 for u in graph[v])
        double += sum(w.get(frozenset([u,v]),0)**2 for u in graph[v])
    assert own+neighbor+double<=len(graph)
    correlations = {}
    for u,v in graph.edges:
        a,b = coefficients[u],coefficients[v]
        subsets = (frozenset((u,)),frozenset((v,)),frozenset((u,v)))
        rho = sum((a.get(s,0)*b.get(s,0) for s in subsets),F(0))
        if independent_check:
            assert rho==direct_moment(laws[u],laws[v])
        correlations[min(u,v),max(u,v)] = rho
    total = sum(map(abs,correlations.values()))
    d = max(dict(graph.degree()).values())
    assert max(F(0),total-double/2)**2<=d*own*neighbor
    assert 4*total**2<=d*len(graph)**2
    return correlations


def stochastic_checks():
    count = 0
    for graph in (nx.cycle_graph(4), nx.cycle_graph(5),nx.complete_bipartite_graph(3,3),
                  nx.hypercube_graph(3)):
        graph = nx.convert_node_labels_to_integers(graph)
        for seed in range(32):
            audit_graph(graph,balanced_laws(graph,seed))
            count += len(graph.edges)
    # Triangle: every closed neighborhood contains vertex zero.
    triangle = nx.complete_graph(3)
    law = {v:((0,),(-1,1)) for v in triangle}
    assert sum(direct_moment(law[u],law[v]) for u,v in triangle.edges)==3
    # Exact nonuniform shared coordinates, with an independent conditional site coin.
    # Values are conditional output means. Center by independent stochastic readout.
    weights = (F(1,6),F(1,3),F(1,2))
    first = [[F(2*i-j-1,6) + F(i==j,4) for j in range(3)] for i in range(3)]
    second = [[F((i+1)*(j+1),8) for j in range(3)] for i in range(3)]
    def center(matrix):
        mean=sum(weights[i]*weights[j]*matrix[i][j] for i,j in product(range(3),repeat=2))
        return [[x-mean for x in line] for line in matrix]
    def projections(m):
        row=[sum(w*x for w,x in zip(weights,line)) for line in m]
        col=[sum(weights[i]*m[i][j] for i in range(3)) for j in range(3)]
        rem=[[m[i][j]-row[i]-col[j] for j in range(3)] for i in range(3)]
        return row,col,rem
    a,b = center(first),center(second)
    assert max(abs(x) for m in (a,b) for line in m for x in line)<=1
    x,y,z = projections(a)
    r,s,t = projections(b)
    norm = sum(weights[i]*weights[j]*a[i][j]*b[i][j] for i,j in product(range(3),repeat=2))
    pieces = (sum(weights[i]*x[i]*r[i] for i in range(3)),
              sum(weights[i]*y[i]*s[i] for i in range(3)),
              sum(weights[i]*weights[j]*z[i][j]*t[i][j] for i,j in product(range(3),repeat=2)))
    assert all(pieces) and norm==sum(pieces)
    print('Heterogeneous signed edge covariances', count, 'nonuniform covariance',norm,flush=True)


def scaled_socket():
    # Degree two, with signed groups on both sides of the K60,60 pivot incidence.
    codes = [0]*4+[1]*4+[2]*3+[3]*4
    rng = Random(329)
    base = []
    for bank in range(2):
        rng.shuffle(codes)
        for j,c in enumerate(codes):
            u=30*bank+2*j+1
            base.extend(((-1)**(c&1)*u,(-1)**(c>>1)*(u+1)))
    placements = {}
    for s in base:
        placements[s] = list(range(60))
        placements[-s] = [(l-(abs(s)-1))%60 for l in range(60)]
    lift = SocketLift([base,tuple(-s for s in base)],60,2,placements=placements,by_sign=True)
    assert not lift.join_components()
    rows = ordinary_rows(tuple(lift.materialize()))
    assert all(row[0]!=0 for row in rows)
    return rows


def check_biased_rates(graph, stars, correlations):
    """Randomized site overrides give independently known biases and edge covariances."""
    degree = max(dict(graph.degree()).values())
    root_lower, _ = sqrt_bounds(degree)
    for denominator in (5, 3500):
        means = {v: F(v % 3 - 1, denominator) for v in graph}
        absolute_mean = sum(map(abs, means.values())) / len(graph)
        square_mean = sum(m * m for m in means.values()) / len(graph)
        bound = absolute_mean + square_mean + (1 - square_mean) / root_lower
        for orientation in (-1, 1):
            erased = F(0)
            signed_linear = F(0)
            for rows in stars.values():
                for _, a, b in rows:
                    u, v = abs(a), abs(b)
                    first = orientation * (1 if a > 0 else -1)
                    second = orientation * (1 if b > 0 else -1)
                    rho = correlations[min(u, v), max(u, v)]
                    # Override site v with its prescribed sign with probability |m_v|.
                    covariance = rho * (1 - abs(means[u])) * (1 - abs(means[v]))
                    linear = first * means[u] + second * means[v]
                    product_mean = means[u] * means[v] + covariance
                    four_times_rate = 1 - linear + first * second * product_mean
                    assert 0 <= four_times_rate <= 4
                    signed_linear += linear
                    erased += max(0, 1 - four_times_rate)
            assert signed_linear == 0 and erased <= graph.number_of_edges() * bound


def native_files(folder):
    for fixture,raw in (('socket',scaled_socket()),('fallback',tuple(balanced_fallback(30)))):
        all_results = []
        for decorated in (False,True):
            path = folder/(fixture+('-decorated' if decorated else '-bare')+'.rows')
            write_native(path,raw,decorated)
            wire=PackedNative(path)
            rows=wire.raw.rows
            if fixture=='socket':
                graph,stars,influence=local_geometry(rows)
                assert len(graph)==3600 and len(stars)==120 and max(influence.values())<=4
                counts=Counter(lit for row in rows for lit in row[1:])
                assert all(counts[u]==counts[-u]==1 for u in graph)
                laws=balanced_laws(graph,531)
                correlations=audit_graph(graph,laws)
                check_biased_rates(graph, stars, correlations)
                mean=F(0)
                for pivot,star in stars.items():
                    arms = [[],[]]
                    for p,a,b in star:
                        edge=tuple(sorted((abs(a),abs(b))))
                        rate=(1+(-1)**((a<0)^(b<0))*correlations[edge])/4
                        arms[p<0].append(rate)
                    mean+=priced_banks(arms)
                rng=Random(934)
                random_bits=[{u:rng.randrange(2) for u in graph} for _ in range(6)]
                exteriors=[{v:int(table_value(law,bits)>0) for v,law in laws.items()}
                           for bits in random_bits]
                assert mean>=len(stars)*cost(15,15)-cost(15,15)*sum(map(abs,correlations.values()))/15
            else:
                try:
                    local_geometry(rows)
                except ValueError as error:
                    assert 'different rows' in str(error)
                else:
                    raise AssertionError('accepted the deliberately colliding fallback')
                graph=nx.Graph((abs(a),abs(b)) for _,a,b in rows)
                shores=nx.bipartite.color(graph)
                assert set(dict(graph.degree()).values())=={30} and len(graph)==60
                # One opposite-shore seed is visible to all members of each output shore.
                exteriors=[{v:(x,y)[shores[v]] for v in graph} for x,y in product((0,1),repeat=2)]
                mean=F(0)
            costs=[]
            for word in exteriors:
                outputs=[wire.word(word,flip) for flip in (0,1)]
                actual=tuple(w.score(wire.rows) for w,_ in outputs)
                assert actual==tuple(estimated for _,estimated in outputs)
                costs.append(actual)
            if fixture=='fallback':
                assert costs==[(0,0)]*4
            all_results.append((mean,costs))
            print(path.name,len(wire.rows),'mean',float(mean),'word losses',costs,flush=True)
        assert all_results[0] == all_results[1]


if __name__=='__main__':
    registered_price()
    exhaust_shared_projections()
    stochastic_checks()
    with TemporaryDirectory() as folder:
        native_files(Path(folder))
