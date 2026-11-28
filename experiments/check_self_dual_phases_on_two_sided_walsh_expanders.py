"""Check the odd-return decoder, spectral residual, phase masses and full named output."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

import networkx as nx

from affordable_source_cuts_on_walsh_expanders import edge_clauses
from bounded_activity_chart_choice import choose_chart, insertion_ratio, partition_bounds
from check_recovering_signed_five_row_paths import literal_loss, scramble
from regular_sector_spectral_sampler import semidefinite
from sampling_the_bipartite_hadamard_source import (
    MASK, WALSH, bent_phases, compression, power_sum, relative_edge, transform)
from self_dual_phases_on_two_sided_walsh_expanders import (
    TwoSidedHadamardLaw, common_frame, self_dual_orbits)


def eight_sites():
    graph = nx.complete_graph(8)
    graph.remove_edges_from((i,i+1) for i in range(0,8,2))
    return graph


def triangle_bridge_base():
    return nx.Graph([
        (0,1),(0,3),(0,5),(0,8),(0,12),(0,13),(1,5),(1,7),(1,11),(1,12),(1,13),
        (2,3),(2,6),(2,7),(2,10),(2,12),(2,13),(3,4),(3,5),(3,8),(3,9),(4,5),
        (4,6),(4,9),(4,11),(4,12),(5,8),(5,12),(6,7),(6,8),(6,9),(6,11),(7,9),
        (7,10),(7,11),(8,10),(8,11),(9,10),(9,13),(10,11),(10,13),(12,13)])


def original_rows(graph):
    edges = sorted(tuple(sorted(edge)) for edge in graph.edges)
    return tuple(row for e,(u,v) in enumerate(edges)
                 for row in edge_clauses(len(graph),e,u,v,True))


def gauge_source(rows,rng):
    names = sorted({abs(v) for row in rows for v in row})
    gauge = rng.sample(names,len(names))
    names = {v:(-new if rng.randrange(2) else new) for v,new in zip(names,gauge)}
    result = []
    for row in rows:
        signed = [names[abs(v)] if v > 0 else -names[abs(v)] for v in row]
        rng.shuffle(signed)
        result.append(tuple(signed))
    rng.shuffle(result)
    return result


def odd_congruences():
    rng = Random(887392)
    for _ in range(128):
        perm = rng.sample(range(16),16)
        gauges = rng.choices((-1,1),k=16)
        scalar = rng.choice((-1,1))
        matrix = [[scalar*gauges[i]*gauges[j]*WALSH[a][b] for j,b in enumerate(perm)]
                  for i,a in enumerate(perm)]
        frame = common_frame(matrix)
        assert sorted(map(abs,frame)) == list(range(1,17))
        recovered = [[(-1 if a*b < 0 else 1)*matrix[abs(a)-1][abs(b)-1]
                      for b in frame] for a in frame]
        assert all(recovered[i][j] == recovered[0][0]*WALSH[i][j]
                   for i in range(16) for j in range(16))
    return 128


def phase_and_marked_weights():
    orbits = self_dual_orbits()
    assert tuple(map(len,orbits)) == (12,8)
    assert len(bent_phases()) == 448
    expected = [(615168,2629888,4748544,4714240,2823424,1017600,209664,18688),
                (614912,2631680,4743168,4723200,2814464,1022976,207872,18944)]
    actual = []
    signs = Counter()
    local_checks = 0
    for group in orbits:
        for raw in group:
            f = compression(raw)
            dual = transform(f)
            sigma = dual[0]*f[0]//4
            assert dual == tuple(4*sigma*x for x in f)
            signs[sigma] += 1
            negative = [[sigma*f[a]*f[b]*WALSH[a][b] < 0 for b in range(16)]
                        for a in range(16)]
            punctures = [raw ^ (1 << (2*a)) for a in range(16)]
            for a,p in enumerate(punctures):
                assert abs(power_sum(raw,p)) == 60
                for b,q in enumerate(punctures):
                    assert abs(power_sum(p,q)) == 57-2*negative[a][b]
                    local_checks += 1
            triangles = []
            for a in range(16):
                edges = Counter(negative[a][b]+negative[a][c]+negative[b][c]
                                for b,c in product(range(16),repeat=2))
                triangles.append(edges)
            coeff = [0]*8
            for a,b in product(range(16),repeat=2):
                for i,left in triangles[a].items():
                    for j,right in triangles[b].items():
                        coeff[i+j+negative[a][b]] += left*right
            assert sum(coeff) == 16**6
            assert tuple(coeff) == expected[len(actual)]
        actual.append(tuple(coeff))
    assert signs == {-1:10,1:10}
    assert tuple(a-b for a,b in zip(*actual)) == tuple(256*(-1)**i*comb(7,i) for i in range(8))
    graph = triangle_bridge_base()
    vertices = (0,1,5,2,6,7)
    marked = set(vertices)
    assert set(graph.subgraph(marked).edges) == {(0,1),(0,5),(1,5),(1,7),(2,6),(2,7),(6,7)}
    assert len(list(nx.edge_boundary(graph,marked))) == 22 and 2*len(marked) < len(graph)
    return tuple(map(len,orbits)),local_checks,16**6


def spectral_tests():
    rng = Random(366)
    almost = nx.complete_bipartite_graph(6,6)
    almost.remove_edges_from((i,i+6) for i in range(6))
    almost.add_edges_from((i,i+1) for i in range(0,12,2))
    graphs = (nx.complete_graph(7),eight_sites(),almost,triangle_bridge_base())
    cuts = tensors = 0
    for graph in graphs:
        n = len(graph)
        assert all(d == 6 for _,d in graph.degree)
        assert semidefinite([[9*n*(i==j)-2*n*int(graph.has_edge(i,j))+12 for j in range(n)]
                             for i in range(n)])
        assert semidefinite([[9*(i==j)+2*int(graph.has_edge(i,j)) for j in range(n)]
                             for i in range(n)])
        edges = tuple(graph.edges)
        for mask in range(1 << n):
            size = mask.bit_count()
            boundary = sum(((mask >> u) ^ (mask >> v)) & 1 for u,v in edges)
            assert 2*n*boundary >= 3*size*(n-size)
            if 0 < size <= n//2:
                assert boundary >= 6
            cuts += 1
        words = (product((-1,0,1),repeat=n) if n <= 8 else
                 (rng.choices((-1,0,1),k=n) for _ in range(2000)))
        for x in words:
            size = sum(a != 0 for a in x)
            boundary = sum((x[u] == 0) != (x[v] == 0) for u,v in edges)
            same = sum(x[u] == x[v] != 0 for u,v in edges)
            assert 2*(4*same+boundary) >= 3*size
            if 2*size > n:
                assert 8*(same+boundary) >= 3*n
            tensors += 1
    x,y = next(pair for pair in bent_phases() if pair[0] != pair[1])
    raw = [x]*6+[y]*6
    assert sum(abs(power_sum(raw[u],raw[v])) != 64 for u,v in almost.edges) == 6
    return cuts,tensors


def gas_comparison():
    graph = nx.cycle_graph(5)
    ports = tuple(frozenset(graph[i]) for i in range(5))
    subsets = [frozenset(s) for k in range(6) for s in combinations(range(5),k)]
    callbacks = [lambda c,off=off:F(1,((sum(c)+off)%5+1) << (150*len(c)))
                 for off in (0,2)]
    scales = [12,8,F(1,1 << 70)]
    callbacks.append(lambda c:F(0))
    masses = []
    checks = 0
    for callback,scale in zip(callbacks,scales):
        weights = {s:prod(callback(frozenset(c)) for c in nx.connected_components(graph.subgraph(s)))
                   for s in subsets}
        exact = {s:sum(w for t,w in weights.items() if t <= s) for s in subsets}
        for s in subsets:
            for v in s:
                true = exact[s]/F(exact[s-{v}])
                for budget in range(3):
                    val = insertion_ratio(ports,callback,s,v,budget,fast_decay=True)
                    assert abs(val-true) <= F(1,1 << (90+64*budget))
                    checks += 1
        z = exact[subsets[-1]]
        masses.append(scale*z)
        for budget in range(3):
            low,high = partition_bounds(ports,callback,budget,fast_decay=True)
            assert low <= z <= high
    assert masses[0]/12 != masses[1]/8
    thresholds = [sum(masses[:i])/sum(masses) for i in (1,2)]
    class Digits:
        def __init__(self,x):
            self.value = x
        def randrange(self,end):
            assert end == 2
            self.value *= 2
            digit = self.value.numerator//self.value.denominator
            self.value -= digit
            return digit
    points = [F(i,61) for i in range(1,61)]
    points += [t+d*F(1,1 << p) for t in thresholds for d in (-1,1) for p in (82,152,196)]
    for point in points:
        true = sum(t <= point for t in thresholds)
        assert choose_chart(ports,callbacks,scales,Digits(point),fast_decay=True) == true
    return checks,len(points)


def decoded_scores():
    rng = Random(733857)
    evaluated = phases = 0
    for graph in (nx.complete_graph(7),eight_sites()):
        original = original_rows(graph)
        for _ in range(4):
            received = gauge_source(original,rng)
            law = TwoSidedHadamardLaw(received)
            for _ in range(4):
                raw = [rng.getrandbits(32) for _ in range(law.n)]
                named = {abs(v):((w >> i) & 1) ^ (v < 0) for w,block in zip(raw,law.blocks)
                         for i,v in enumerate(block)}
                score = 0
                for u,v,p,q in law.edges:
                    named[abs(p)],named[abs(q)] = rng.randrange(2),rng.randrange(2)
                    signed = 2-2*((named[abs(p)] ^ (p<0)) + (named[abs(q)] ^ (q<0)))
                    score += 256+signed*power_sum(raw[u],raw[v])//2
                assert literal_loss(received,named) == score
                evaluated += len(received)
            for i,(f,_) in enumerate(law.phases):
                raw = tuple(f ^ (MASK if rng.randrange(2) else 0) for _ in law.blocks)
                assert law.majority(raw) == i and law.core_weight(raw) == 1
                assert law.residual_probability(raw) == 0
                phases += 1
    x,y = next(p for p in bent_phases() if p[0] != p[1])
    tied = tuple((x,y)[i%2] for i in range(law.n))
    assert law.majority(tied) is None
    # The same cold envelope with a shorter denominator makes the exact atom comparison cheap.
    law.ratio = F(1,1 << 249)
    p = law.residual_probability(tied)
    assert 0 < p < 1
    assert p / (1 << (372*law.n)) == law.core_weight(tied) / (1 << law.n)
    f = law.phases[0][0]
    assert law.component_term((f,f),(0,),(f^1,)) == relative_edge(law.ratio,60)**6
    bad = list(original)
    for i,row in enumerate(original[:2048]):
        x0 = abs(row[0])-1
        bad[i] = ((-1 if row[0] < 0 else 1)*((x0 ^ 2)+1),*row[1:])
    for negative in (bad, original_rows(nx.complete_bipartite_graph(6,6))):
        try:
            TwoSidedHadamardLaw(negative)
        except ValueError:
            continue
        raise AssertionError("accepted an incompatible odd cycle or lower spectral bound")
    return evaluated,phases,2


def microscopic(decorated):
    rows = original_rows(eight_sites())
    rng = Random(587506+decorated)
    printed,rename = scramble(rows,decorated,rng)
    law = TwoSidedHadamardLaw.from_printed(printed)
    named = law.sample_exact(rng)
    old = {v:named[abs(rename(v))] ^ (rename(v)<0) for row in rows for v in map(abs,row)}
    assert literal_loss(rows,old) == literal_loss(printed,named) == 3*len(rows)//32
    factors,(low,high) = law.partition_factors(F(1,1 << 2048))
    assert factors[0] == (2,len(rows)+9) and factors[1][1] == len(rows)//4
    assert factors[2][1] == 24 and low == 20 and high/low <= 1+F(1,1 << 2048)
    return len(printed),len(named),3*len(rows)//32


if __name__ == "__main__":
    print("odd congruences",odd_congruences())
    print("phase orbits, punctured pairings, coordinate assignments per marked table",
          *phase_and_marked_weights())
    print("spectral cuts and ternary sign words",*spectral_tests())
    print("fast insertion ratios and chart choices",*gas_comparison())
    print("renamed row scores, oriented phase tests, rejected inputs",*decoded_scores())
    for decoration in (False,True):
        print("full microscopic NAE",decoration,microscopic(decoration))
