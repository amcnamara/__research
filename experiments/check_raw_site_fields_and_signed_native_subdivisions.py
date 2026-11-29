"""Compare the raw site reader with binomial fibers and contract a truly interacting nonplanar core."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

import networkx as nx

from planar_cold_responses_on_hidden_sixty_site_stars import pair
from rounding_noisy_conditionals_on_cold_sat_row_bases import COLD
from soft_site_parity_reads_on_subdivided_native_bundle_graphs import ContractedSpinPaths, RawBundleProbes


def binomial_fiber(evidence, parity, w):
    """Sum over all 30 site bits at specified bundle parity and partially observed labels."""
    unused = 30-len(evidence)
    if unused:
        return (1<<(unused-1))*(1+w)**len(evidence)
    return sum(comb(30,k)*w**k for k in range((sum(evidence)^parity)%2,31,2))


def direct(reader, records, history, scope, copies):
    current = (scope ^ reader.reference).bit_length()-1
    previous = defaultdict(dict)
    for mask,bit in history:
        site = (mask ^ reader.reference).bit_length()-1
        previous[reader.group[site]][site] = bit
    w = COLD**copies
    zones = {}
    for v in reader.chart.graph:
        observed = tuple(previous[v].values())
        zones[v] = [binomial_fiber(observed,p,w) for p in (0,1)]
    total = part = 0
    for spins in product((0,1),repeat=len(reader.bundles)):
        energy = sum(spins[a]^spins[b]^sign for (a,b),sign in records)
        weight = COLD**energy*prod(zones[v][spins[v]] for v in reader.chart.graph)
        if current == reader.special:
            conditional = F(spins[reader.left]^spins[reader.right])
        else:
            v = reader.group[current]
            observed = tuple(previous[v].values())
            unassigned = 29-len(observed)
            if unassigned:
                conditional = F(1,2)
            else:
                numerator = sum(comb(29,j)*w**j for j in range(30)
                                if (sum(observed)+j+spins[v])%2==1)
                conditional = numerator/(1+w)**29
        total += weight
        part += weight*conditional
    return part/total


def exact_controls():
    rng = Random(593070)
    compared = 0
    for graph in (nx.path_graph(5), nx.cycle_graph(5), nx.lollipop_graph(3,2),
                  nx.complete_graph(4), nx.complete_bipartite_graph(3,3)):
        records = [(pair(*e),rng.randrange(2)) for e in graph.edges for _ in range(3)]
        bundles = [tuple(range(30*i,30*i+30)) for i in graph]
        reader = RawBundleProbes(bundles,graph,records)
        history = []
        for i,scope in enumerate(reader.scopes):
            if i%30 in (0,28,29) or i+1==len(reader.scopes):
                for copies in (1,3):
                    exact = direct(reader,records,history,scope,copies)
                    predicted = reader.read(history,scope,copies)
                    assert predicted == exact
                    compared += 1
            history.append((scope,rng.randrange(2)))
    return compared


def long_core():
    base = nx.complete_bipartite_graph(3,3)
    graph = nx.Graph()
    fresh = len(base)
    for a,b in base.edges:
        path = [a]+list(range(fresh,fresh+199))+[b]
        fresh += 199
        nx.add_path(graph,path)
    graph.add_nodes_from(range(fresh))
    edges = sorted(pair(*e) for e in graph.edges)
    target = (26*30*len(graph)+24)//25
    excess = target-31*len(edges)
    assert 0 < excess < 2*len(edges)
    records = []
    for i,edge in enumerate(edges):
        intended = (i%7==2)
        rows = [int(intended)]*16 + [1^int(intended)]*15
        if i<excess//2:
            rows.extend((0,1))
        if excess%2 and i==excess//2:
            rows.append(int(intended))
        records.extend((edge,bit) for bit in rows)
    chart = ContractedSpinPaths(graph,records)
    assert all(c>0 for c in chart.influences.values())
    assert len(records)==target and set(chart.core)==set(base)
    assert chart.influence < F(2,3)
    fields = {v:(1,1) for v in graph}
    for v in (0,1,6,208,1000):
        fields[v] = (7,2) if v%2 else (1,11)
    tests = ({"one":0},{"one":203},{"opposite":edges[100]})
    for query in tests:
        result = chart.probability(fields,exact_cap=0,**query)
        exact = chart.probability(fields,exact_cap=8,**query)
        assert abs(result-exact) < F(1,2500)
    return len(base),len(graph),30*len(graph),len(records),float(chart.influence),len(tests)


if __name__ == "__main__":
    print("Exact named-query comparisons across five connected graphs",exact_controls(),flush=True)
    print("Nonplanar core, bundles, named sites, active signed rows, influence and checks",long_core(),flush=True)
