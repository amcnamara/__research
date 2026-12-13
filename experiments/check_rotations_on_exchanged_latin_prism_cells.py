"""Independent local census, including the cases with one impossible sector."""
from collections import Counter
from itertools import permutations, product

import networkx as nx


def local(tags):
    # Edge (i,j) has Latin color i+j and rotation j-i. Remove one edge per color.
    move = {((d-c)%3,(2*d-c)%3):c for c,d in enumerate(tags)}
    terms = []
    for p in permutations(range(3)):
        keep,send = [],[]
        for i,j in enumerate(p):
            if (i,j) in move:
                send.append(move[i,j])
            else:
                keep.append((i+j)%3)
        if len(set(keep))==len(keep):
            assert all((j-i)%3==p[0] for i,j in enumerate(p))
            assert sorted(keep+send)==[0,1,2]
            assert set(send)=={c for c,t in enumerate(tags) if t==p[0]}
        else:
            assert len(keep)==2 and len(send)==1
        terms.append((p,tuple(keep),tuple(send)))
    assert sum(len(k)==len(set(k)) for _,k,_ in terms)==3
    return terms


def enumerate_choices(route,tags):
    jobs = []
    for i,cell in enumerate(tags):
        opts = []
        for p,k,s in local(cell):
            z = [(i,c) for c in k]+[route[i,c] for c in s]
            flags = tuple(c in s for c in range(3)) if len(k)==len(set(k)) else None
            opts.append((p,z,flags))
        jobs.append(opts)
    counts = Counter()
    for trial in product(*jobs):
        good = len({q for t in trial for q in t[1]})==3*len(jobs)
        filtered = (all(t[2] is not None for t in trial) and
                    all(trial[i][2][j]==trial[u][2][v] for (i,j),(u,v) in route.items()))
        assert good==filtered
        if good:
            counts[int(trial[0][0][0]==1)] += 1
    return counts[0],counts[1]


def routing(graph):
    return {(i,j):(u,list(graph[u]).index(i))
            for i in graph for j,u in enumerate(graph[i])}


if __name__=="__main__":
    parallel = {(i,j):(1-i,j) for i in range(2) for j in range(3)}
    all_tags = list(product(range(3),repeat=3))
    hist = Counter(enumerate_choices(parallel,tags) for tags in product(all_tags,repeat=2))
    assert sum(hist.values())==729 and hist[1,0] and hist[0,1]
    print("all 729 two-cell rotations",hist)
    for g,expected in [(nx.complete_graph(4),(2,1)),(nx.complete_bipartite_graph(3,3),(4,2))]:
        got = enumerate_choices(routing(g),[(0,1,2)]*len(g))
        assert got==expected
        print("cells",len(g),"joint matchings checked",6**len(g),"sectors",got)
