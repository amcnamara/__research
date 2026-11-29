"""Labelled graph recognition, literal odd decoding, and a cographic obstruction."""

from collections import Counter
from itertools import combinations,product
from random import Random

import networkx as nx

from graphic_row_syndromes_on_signed_pivot_clauses import decode,graphic_edges,row_check
from interpolating_a_basis_of_the_original_pivot_parities import odd_target
from signed_population_classes_on_robust_row_inputs import loss


def far_matching(graph,group,girth,rng):
    """Pair an even group while keeping girth, using a remote edge switch if needed."""
    remaining = list(group)
    rng.shuffle(remaining)
    pairs = []
    while remaining:
        a = remaining.pop()
        near = nx.single_source_shortest_path_length(graph,a,cutoff=girth-2)
        pos = next((k for k,b in enumerate(remaining) if b not in near),None)
        if pos is not None:
            b = remaining.pop(pos)
            graph.add_edge(a,b)
            pairs.append((a,b))
            continue
        b = remaining.pop()
        forbidden = set(near) | set(nx.single_source_shortest_path_length(graph,b,cutoff=girth-2))
        index = next((k for k,(u,v) in enumerate(pairs) if u not in forbidden and v not in forbidden),None)
        if index is None:
            raise ValueError("group is too small for the guaranteed remote edge switch")
        u,v = pairs.pop(index)
        graph.remove_edge(u,v)
        graph.add_edges_from(((a,u),(b,v)))
        pairs.extend(((a,u),(b,v)))
    return pairs


def path_layout(base_edges,length,girth,defects=(),boost=False,seed=42):
    """Each long exterior edge path contributes one syndrome type on its labelled rows."""
    graph = nx.Graph()
    rng = Random(seed)
    core,groups = [],[]
    site = max(max(e) for e in base_edges)
    for u,v in base_edges:
        path = [u,*range(site+1,site+length),v]
        site += length-1
        group = []
        for a,b in zip(path,path[1:]):
            r = -1-len(core)
            graph.add_edges_from(((a,r),(r,b)))
            group.append(r)
            core.append((a,b))
        groups.append(group)
    rows,pivots = [],[]
    labels = [[] for _ in groups]
    for j,group in enumerate(groups):
        pairs = far_matching(graph,group,girth,rng)
        for k,(a,b) in enumerate(pairs):
            site += 1
            p = site
            pivots.append(p)
            a1,a2 = core[-1-a]
            b1,b2 = core[-1-b]
            labels[j].extend((len(rows),len(rows)+1))
            rows.extend(((p,-a1,a2),(-p,-b1 if j in defects and k==0 else b1,b2)))
            for t in range(28):
                u,v = site+1,site+2
                site += 2
                rows.append((p,-u,v) if t<14 else (-p,u,v))
    if boost:
        # Each new star attaches at one old site. Both endpoints of a real core row reach degree 30.
        for v in map(abs,rows[labels[0][0]][1:]):
            degree = sum(v in map(abs,r) for r in rows)
            for _ in range(30-degree):
                site += 1
                p = site
                pivots.append(p)
                for i in range(30):
                    u,z = site+1,site+2
                    site += 2
                    u = v if i==0 else u
                    rows.append((p,-u,z) if i<15 else (-p,u,z))
    return rows,pivots,labels


def prism(k):
    top = [(i+1,(i+1)%k+1) for i in range(k)]
    bottom = [(k+u,k+v) for u,v in top]
    vertical = [(i+1,i+1+k) for i in range(k)]
    return top+bottom+vertical


def scrambler(rows,rng):
    variables = sorted({abs(v) for row in rows for v in row})
    names = variables.copy()
    rng.shuffle(names)
    code = {v:rng.choice((-1,1))*u for v,u in zip(variables,names)}
    indices = list(range(len(rows)))
    rng.shuffle(indices)
    out = []
    for e in indices:
        r = [code[abs(v)]*(1 if v>0 else -1) for v in rows[e]]
        rng.shuffle(r)
        out.append(tuple(r))
    return out


def literal_girth(rows):
    graph = nx.Graph()
    for e,row in enumerate(rows,1):
        graph.add_edges_from((-e,abs(v)) for v in row)
    assert nx.is_connected(graph)
    return nx.girth(nx.k_core(graph,k=2))


def exhaustive_decoding():
    # All syndromes, all original words and every 15+15-level operation use separate oracles.
    tetra = [(1,2,3),(-1,4,5),(2,-4,6),(-3,5,-6)]
    graph_bits = [(1,3,5),(2,3,6),(2,4,5),(1,4,6)]
    rows = tetra+graph_bits
    variables = range(1,7)
    patterns = [sum((sum(x[abs(v)-1] for v in r)%2) << j for j,r in enumerate(rows))
                for x in product(range(2),repeat=6)]
    checks = 0
    for targets in range(2**len(rows)):
        signed = [tuple((v if i!=0 or odd_target(r)==(targets>>j&1) else -v)
                        for i,v in enumerate(r)) for j,r in enumerate(rows)]
        result = decode(signed)
        assert result is not None and len(result.errors)==min((w^targets).bit_count() for w in patterns)
        assert set(result.word)==set(variables) and result.loss==loss(signed,result.word)
        checks += 1
    return checks


def real_prisms():
    out = []
    for k,length,girth in ((4,8,5),(6,24,7),(8,32,8),(10,48,9)):
        base = prism(k)
        bad = set(range(2*k,3*k,2))
        rows,pivots,labels = path_layout(base,length,girth,bad,boost=k==4)
        assert loss(rows,dict.fromkeys({abs(v) for r in rows for v in r},0))==0
        actual_girth = literal_girth(rows)
        assert actual_girth>=girth
        counts = Counter(v for r in rows for v in r)
        assert all(counts[p]==counts[-p]==15 for p in pivots)
        if k==4:
            assert all(counts[v]+counts[-v]>=30 for v in map(abs,rows[labels[0][0]]))
        for seed in (277,911):
            signed = scrambler(rows,Random(seed))
            result = decode(signed,force_recognition=True)
            assert result is not None and result.dimension==k+1
            assert len(result.errors)==k//2 and result.loss<3*len(rows)/32
            out.append((len(rows),actual_girth,result.dimension,len(result.errors),result.loss))
    return out


def nonplanar():
    base = [(i,j) for i in range(1,4) for j in range(4,7)]
    rows,_,labels = path_layout(base,16,7,{0,3},seed=43)
    signed = scrambler(rows,Random(17))
    assert decode(signed,force_recognition=True) is None
    _,_,columns,k = row_check(rows)
    chosen = [columns[l[0]] for l in labels]
    assert all(len({columns[e] for e in path})==1 for path in labels)
    assert k==4 and 0 not in chosen and len(set(chosen))==9
    count = sum(a^b^c==0 for a,b,c in combinations(chosen,3))
    assert count==6 and len(set(columns))==10
    girth = literal_girth(rows)
    return len(rows),girth,k,len(chosen),count


if __name__=="__main__":
    print("exhaustive target decodings",exhaustive_decoding())
    print("prism rows, actual girth, syndrome rank, optimum parity errors, literal loss",real_prisms())
    print("nongraphic rows, actual girth, minor rank, edges, triangles",nonplanar())
