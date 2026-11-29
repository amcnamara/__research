"""Independently enumerate physical spins and check a long signed, fixed-weight meter history."""

from fractions import Fraction as F
from itertools import count
from math import prod
from random import Random

from normalized_sat_parities_from_replica_cluster_characters import BipartiteCluster, ReplicaReader, TreeCluster
from rounding_noisy_conditionals_on_cold_sat_row_bases import COLD


PENALTY = 2*COLD/(1+COLD**2)


def enumerate_moments():
    comparisons = 0
    for d in (2,3):
        sites = list(range(2*d))
        flips = {0,2*d-1}
        graph = [(u,v,(u in flips)^(v in flips)) for u in sites[:d] for v in sites[d:]]
        model = BipartiteCluster(sites[:d],sites[d:],flips,PENALTY)
        atoms = [(x,PENALTY**sum(((x>>u)^(x>>v)^s)&1 for u,v,s in graph)) for x in range(1<<(2*d))]
        total = sum(q for _,q in atoms)
        for mask in range(1<<(2*d)):
            marks = {j for j in sites if (mask>>j)&1}
            actual = sum((-1)**((x&mask).bit_count()%2)*q for x,q in atoms)/total
            assert F(model.moment(marks),model.total)==actual
            comparisons += 1
    return comparisons


def mixed_programs(rng):
    first = BipartiteCluster((0,1),(2,3),{1,2},PENALTY)
    tree = [(4,5,1),(5,6,0)]
    second = TreeCluster((4,5,6),tree,PENALTY)
    graph = [(u,v,int((u==1)^(v==2))) for u in (0,1) for v in (2,3)]+tree
    model = ReplicaReader([first,second])
    sites = list(range(7))
    weights = [PENALTY**sum(((x>>u)^(x>>v)^s)&1 for u,v,s in graph) for x in range(128)]
    for _ in range(80):
        factors = [(rng.sample(sites,rng.randrange(1,6)),rng.randrange(2),COLD**rng.choice((1,2,24)))
                   for _ in range(rng.randrange(6))]
        marks = rng.sample(sites,rng.randrange(1,6))
        atoms = [w*prod(t**(sign^((x&sum(1<<u for u in row)).bit_count()%2))
                         for row,sign,t in factors) for x,w in enumerate(weights)]
        expected = sum(v for x,v in enumerate(atoms) if (x&sum(1<<u for u in marks)).bit_count()%2)/sum(atoms)
        assert model.read(factors,marks)==expected
    return 80


def long_history(steps):
    """Four logical dependencies, many separately realized ordinary copies and signed equality paths."""
    names = count()
    records = []
    for j in range(steps+1):
        if j in (0,1,2,3,steps):
            records.append((j,"data"))
        records.append((j,"meter"))
    paths = [[] for _ in range(59+steps+1)]
    scopes = {}
    for j,tag in records:
        row = []
        for site in (*range(59),59+j):
            v = next(names)
            paths[site].append(v)
            row.append(v)
        scopes[j,tag] = row
    flips = {v for path in paths for v in path if v%7 in (1,4)}
    def toggle(row):
        return len(set(row)&flips)%2
    clusters = [TreeCluster(path,[(u,v,(u in flips)^(v in flips)) for u,v in zip(path,path[1:])],PENALTY)
                for path in paths]
    factors = []
    for (j,tag),scope in scopes.items():
        if tag=="data" or j<steps:
            sign = (j+int(tag=="meter"))%2
            factors.append((scope,sign^toggle(scope),COLD**(24 if tag=="meter" else 1)))
    mark = scopes[steps,"meter"]
    answer = ReplicaReader(clusters).read(factors,mark,bits=48)
    if toggle(mark):
        answer = 1-answer
    # The last data/meter pairs are joined by one distinct tree edge in each of 60 clusters.
    # Earlier logical dependencies use disjoint intervals, so their factors cancel in this ratio.
    spin = (-1)**(steps%2)*(1-COLD)/(1+COLD)*((1-PENALTY)/(1+PENALTY))**60
    assert abs(answer-(1-spin)/2)<=F(1,1<<48)
    return sum(map(len,paths)),len(factors),float(answer)


if __name__=="__main__":
    print("Exact bipartite characters and independently enumerated signed probability comparisons",
          enumerate_moments(),mixed_programs(Random(90993)),flush=True)
    large = BipartiteCluster(range(40),range(40,80),{3},PENALTY)
    first_moment = large.moment({2,5})
    crossed = large.moment({2,40})
    assert 0<first_moment<large.total and 0<crossed<large.total
    assert large.moment({2,3})==-first_moment
    print("K(40,40) exact boundary table bit length",large.total.bit_length(),flush=True)
    print("Replica sites, active logical scopes and transported comparison",long_history(180),flush=True)
