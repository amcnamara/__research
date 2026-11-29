"""Exact local density prices and labelled Fano obstructions on genuine 15+15 sources."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random

import networkx as nx

from check_graphic_row_syndromes_on_signed_pivot_clauses import far_matching,literal_girth
from graphic_row_syndromes_on_signed_pivot_clauses import indices,row_check
from signed_population_classes_on_robust_row_inputs import loss


def cycle_print(columns,length,girth,seed):
    """A bounded-weight parity-check matrix as the permitted cycle indicators of a pivot layout."""
    if length%2 or length<4 or not columns or min(columns)<1:
        raise ValueError("need an even cycle length and nonzero binary columns")
    graph = nx.Graph()
    rng = Random(seed)
    dependencies = max(x.bit_length() for x in columns)
    groups = [[] for _ in range(dependencies)]
    core,unpaired = [],[]
    site = 0
    for j,col in enumerate(columns):
        checks = list(indices(col))
        m = length+len(checks)%2
        sites = list(range(site+1,site+m+1))
        site += m
        use = {i*m//len(checks):h for i,h in enumerate(checks)}
        paired = []
        for i,(u,v) in enumerate(zip(sites,sites[1:]+sites[:1])):
            e = -1-len(core)
            core.append((u,v,j))
            graph.add_edges_from(((u,e),(e,v)))
            if i in use:
                h = use[i]
                graph.add_edge(e,("check",h))
                groups[h].append(e)
            else:
                paired.append(e)
        unpaired.append(paired)
    if max(map(len,groups))>30:
        raise ValueError("a binary check uses more than thirty core rows")
    for group in unpaired:
        groups.extend(far_matching(graph,group,girth,rng))
    rows,pivots=[],[]
    labels = [[] for _ in columns]
    for group in groups:
        if not group:
            continue
        site += 1
        pivot = site
        pivots.append(pivot)
        for i in range(30):
            if i<len(group):
                u,v,j = core[-1-group[i]]
                labels[j].append(len(rows))
            else:
                u,v = site+1,site+2
                site += 2
            rows.append((pivot,-u,v) if i<15 else (-pivot,u,v))
    return rows,labels,pivots


def span(vectors):
    result = {0}
    for v in vectors:
        result.update([x^v for x in result])
    return result


def fano_restrictions():
    fano = list(range(1,8))
    line_basis = [sum(1 << j for j,v in enumerate(fano) if v>>i & 1) for i in range(3)]
    dual_basis = []
    for x in range(1,1<<7):
        if all((x&m).bit_count()%2==0 for m in line_basis) and x not in span(dual_basis):
            dual_basis.append(x)
    dual = [sum((m>>j&1) << i for i,m in enumerate(dual_basis)) for j in range(7)]
    out=[]
    for columns,length,girth,seed in ((fano,32,7,613),(dual,32,7,137)):
        rows,labels,pivots = cycle_print(columns,length,girth,seed)
        counts = Counter(v for r in rows for v in r)
        assert all(counts[p]==counts[-p]==15 for p in pivots)
        assert all(len({abs(v) for r in rows if p in map(abs,r) for v in r if abs(v)!=p})==60 for p in pivots)
        assert loss(rows,dict.fromkeys({abs(v) for r in rows for v in r},0))==0
        _,_,H,k = row_check(rows)
        chosen = [H[path[0]] for path in labels]
        assert all(len({H[e] for e in path})==1 for path in labels)
        logical_rank = len(span(columns)).bit_length()-1
        assert k==7-logical_rank
        logical_rows = [sum(1<<j for j,m in enumerate(columns) if m>>i&1)
                        for i in range(max(x.bit_length() for x in columns))]
        possible = span(logical_rows)
        for t in range(128):
            value = 0
            for j in indices(t):
                value ^= chosen[j]
            assert (value==0)==(t in possible)
        triangles = sum(a^b^c==0 for a,b,c in combinations(chosen,3))
        measured = literal_girth(rows)
        assert measured>=girth and len(set(chosen))==7 and 0 not in chosen
        out.append((len(rows),measured,k,triangles))
    assert out[0][-2:]==(4,0) and out[1][-2:]==(3,7)
    return out


def local_prices():
    # Use the union-bound choice C at k=60. Even the weaker eta<=1/2 gives ample slack.
    slots=60
    tau=Fraction(1,1<<87)
    C=int(16*slots*(slots+1)/tau**2)
    # Test a range of possible external congestion constants. No numerical value is assumed.
    trials=[]
    for D in (16,16**4,16**64):
        colors=1+slots*D**slots
        B=2+colors*slots*C
        for K in (1,12,1024,2**128):
            a=1
            while True:
                log_upper=(30*C).bit_length()+16*a*B.bit_length()
                distance=3*2**a-2
                remainder=Fraction(K*log_upper,distance)
                ratio=Fraction(1,30)*(1+slots/((1-2*tau)*C))
                if remainder<1 and 29*ratio<1-remainder:
                    break
                a *= 2
            assert 29*ratio/(1-remainder)<1
            trials.append((D.bit_length(),K.bit_length(),a))
    return len(trials),max(a for _,_,a in trials)


if __name__=="__main__":
    print("regular-cover arithmetic certificates and largest exponent parameter",local_prices())
    print("Fano-dual and Fano restrictions (rows, girth, rank, triangles)",fano_restrictions())
