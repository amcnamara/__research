"""A physical 13/14 control on the same paired destination lists."""
from itertools import product
import networkx as nx
from check_the_conflicts_of_paired_demand_rows import Paired


def doubled(p, x):
    """Allow exactly one prescribed pair of negative tokens to share."""
    pos = {}
    for b in (1,0):
        rows = sorted(t for t in p.leaves if t[1]==b)
        destinations = {}
        for a,s,j in rows:
            excluded = None if b else p.shift[pos[a,1,j]]
            destinations[a,s,j] = {i for i in p.leaves[a,s,j] if x[i]==b and i!=excluded}
        used = set()
        if not b:
            u,v,*rows = rows
            dest = min(destinations[u]&destinations[v])
            used.add(dest)
            pos[u] = pos[v] = dest
            lost = p.exclusions[dest,u,v]
        g = nx.Graph()
        for t in rows:
            g.add_edges_from((t,i) for i in destinations[t]-used)
        match = nx.bipartite.maximum_matching(g,top_nodes=rows)
        pos.update((t,match[t]) for t in rows)
    return pos,lost


def check(sign):
    from check_each_record_of_the_two_shared_charge_graphs import completions, Demands
    completions(Demands(sign))
    p = Paired(sign,3,reverse=2)
    x = [int(i < 15+14*(j==0)) for j,group in enumerate(p.sites) for i,_ in enumerate(group)]
    assert sum(x)==p.size+14
    pos,lost = doubled(p,x)
    wrong = p.score(1-sign,x,pos)
    assert wrong == [lost]
    home = [int(i < 15+13*sign*(j==0)) for j,group in enumerate(p.sites) for i,_ in enumerate(group)]
    assert p.score(sign,home,p.assign(home))==[]
    print("Sign, wrong weight, erased clause, surviving clauses",sign,sum(x),lost,len(p.rows)-1,flush=True)


if __name__ == '__main__':
    for n in (13,14):
        counts = [sum((1+sum(v))%q==0 for v in product(range(2),repeat=n))
                  for q in (3,5,15)]
        assert counts[2]==n-13
        print(n,counts,flush=True)
    check(0)
    check(1)
