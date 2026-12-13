"""Independent edge-by-edge enumeration on the first recovered Petersen superposition."""
from collections import Counter
import networkx as nx
from check_recognized_cubic_prism_superpositions import multiplier,scrub
from recovering_a_coupled_flow_through_petersen_six_terminals import Transfer,hull,edge
from deciding_the_coupled_marker_on_recognized_cubic_reductions import all_colorings


def direct(g):
    # Order by the number of neighbors already colored in the line graph.
    order = []
    incident = {x:[] for x in g}
    live = set(edge(*e) for e in g.edges)
    while live:
        x,y = max(live,key=lambda p:(sum(len(incident[z]) for z in p),p))
        prev = tuple(incident[x]+incident[y])
        incident[x].append(len(order))
        incident[y].append(len(order))
        live.remove((x,y))
        order.append(((x,y),prev))
    values = [0]*len(order)
    def step(i):
        if i==len(order):
            yield dict(zip((e for e,_ in order),values))
            return
        used = {values[k] for k in order[i][1]}
        for c in (1,2,3):
            if c not in used:
                values[i] = c
                yield from step(i+1)
    yield from step(0)


def check():
    g = scrub(hull(nx.complete_graph(4)),3718)
    t = Transfer(g)
    seen = Counter(tuple(sorted(t.contract(w).items())) for w in direct(g))
    z = multiplier(t.base)
    assert seen=={tuple(sorted(c.items())):z for c in all_colorings(t.base)}
    assert len(seen)==6 and z==192
    print("v, direct colorings, old colorings, multiplier",len(g),sum(seen.values()),len(seen),z)


if __name__=="__main__":
    check()
