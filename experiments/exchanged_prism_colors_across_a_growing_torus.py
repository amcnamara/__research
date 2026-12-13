"""One remote exceptional tag changes the marker odds on a cubic array of Latin blocks."""
from itertools import product

import networkx as nx
import numpy as np

from exchanged_latin_blocks_at_the_prism_marker import exchange, ordered_program
from linear_positive_triples_on_a_programmable_prism import Split
from perfect_matchings_in_received_exact_one_prism_ports import exact_permanent
from rotation_covers_for_exchanged_latin_prism_colors import RotationCover


def decorated_grid(s):
    graph = nx.Graph()
    for i,j in product(range(s),repeat=2):
        k = 4*(s*i+j)
        graph.add_edges_from((k+d,k+(d+1)%4) for d in range(4))
        graph.add_edge(k,4*(s*i+(j+1)%s)+2)
        graph.add_edge(k+1,4*(s*((i+1)%s)+j)+3)
    return graph


def core_counts(s):
    """A separate exponential-in-side row transfer on the intact grid."""
    shape = 1<<s
    base = np.zeros((2,shape,shape),dtype=object)
    # E,S,W,N. The residual square must match its unused corners internally.
    choices = {0:2,3:1,6:1,9:1,12:1,15:1}
    for up,down,right in product(range(shape),repeat=3):
        factor = 1
        for i in range(s):
            mask = ((right>>i&1)+2*(down>>i&1)+4*(right>>((i-1)%s)&1)+8*(up>>i&1))
            factor *= choices.get(mask,0)
            if not factor:
                break
        base[right&1,up,down] += factor
    power = np.linalg.matrix_power(sum(base),s-1)
    return tuple(int(np.trace(x@power)) for x in base)


def network(s,h):
    if s<2 or s%2 or h<1:
        raise ValueError("even side and positive chain length required")
    graph = decorated_grid(s)
    a,b = 4*s*s,4*s*s+1
    graph.remove_edge(0,6)
    graph.add_edges_from(((0,a),(b,6)))
    default = {(k,k+1) for k in range(0,4*s*s,2)}
    middle = None
    for path in (0,1):
        prev = a
        for j in range(h):
            k = a+2+6*(path*h+j)
            graph.add_edges_from((k+i,k+3+v) for i,v in product(range(3),repeat=2)
                                 if (i,v)!=(0,0))
            graph.add_edge(prev,k)
            if path==0:
                default.update(((prev,k),(k+1,k+4),(k+2,k+5)))
                if j==h//2:
                    middle = k
            else:
                default.update(((k,k+4),(k+1,k+3),(k+2,k+5)))
            prev = k+3
        graph.add_edge(prev,b)
        if path==0:
            default.add((prev,b))
    assert nx.is_connected(graph) and nx.is_bipartite(graph)
    assert nx.is_perfect_matching(graph,default) and set(dict(graph.degree()).values())=={3}
    mate = dict(default)|{v:u for u,v in default}
    order = {u:[mate[u]]+sorted(set(graph[u])-{mate[u]}) for u in graph}
    # Mark port one of cell zero and retain rotation zero at every default.
    order[0] = [1,a,3]
    route = {(u,c):(v,order[v].index(u)) for u in order for c,v in enumerate(order[u])}
    tags = [(0,1,2)]*len(order)
    original = exchange(route,tags)
    tags[middle] = (0,1,1)
    changed = exchange(route,tags)
    edits = [i for i,(x,y) in enumerate(zip(original,changed)) if x!=y]
    assert len(edits)==2 and all(i//9==middle and i%9 not in (0,4,8) for i in edits)
    assert sorted(original[i][2] for i in edits)==sorted(changed[i][2] for i in edits)
    return original,changed,middle,nx.shortest_path_length(graph,0,middle)


def ordered_swap(original,changed):
    default = {9*i+4*j for i in range(len(original)//9) for j in range(3)}
    g = ordered_program(original,1,default)
    x,y = (i+1 for i,(e,f) in enumerate(zip(original,changed)) if e!=f)
    m = len(original)
    rows = g.rows[:2*m//3]+tuple(tuple({x:y,y:x}.get(e,e) for e in r)
                                 for r in g.rows[2*m//3:])
    other = Split(rows,by_color=True)
    assert g.program.default==other.program.default
    assert other.lift(sum(1<<e for e in default))==other.program.default
    assert sum(i!=j for i,j in zip(g.program.successor,other.program.successor))==4
    for row in rows[2*m//3:]:
        assert len({changed[i-1][2] for i in row})==1
    return g,other


def verify(s,h):
    t,d,middle,distance = network(s,h)
    a,b = core_counts(s)
    expect = ((2*a*8**h,b*16**h),(a*8**h,0))
    if h==4*s*s:
        assert expect[0][1]*2*9**(s*s)>=expect[0][0]*16**(s*s)
    for j,rows in enumerate((t,d)):
        z = RotationCover(rows,1)
        assert z.branch==((middle,) if j else ())
        assert tuple(map(len,z.parts))==((1,0) if j else (1,1))
        assert z.overlap(tuple(9*i+4*k for i in range(z.m) for k in range(3)),0)
        if s==2:
            assert z.counts(exact_permanent)==expect[j]
        del z
    if s==2:
        ordered_swap(t,d)
    print("side, paths, cells, distance, B0, B1, sector lengths",
          s,h,len(t)//9,distance,a,b,
          [[v.bit_length() for v in pair] for pair in expect],flush=True)


if __name__=="__main__":
    for spec in ((2,1),(2,2),(2,4),(4,64),(6,144)):
        verify(*spec)
