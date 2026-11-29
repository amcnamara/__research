"""Literal controls for the six/seven signed-pair boundary and the ternary backtrace."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from signed_cut_or_clique_forest_on_ordinary_triples import (
    Step, antibalanced_clique, construct, construct_printed, cut_decomposition, exact_order, extend,
    matched, signed_graph, signed_pair_count, steiner_block_word, steiner_cap_word, steiner_printed_word,
)


def assignments(names):
    names = tuple(names)
    return (dict(zip(names,w)) for w in product((0,1),repeat=len(names)))


def verify_graph(g):
    cut,marks,steps = cut_decomposition(g)
    score = matched(g,cut)
    optimum = max(matched(g,x) for x in assignments(g))
    reward = sum(s.reward for s in steps)
    assert 4*optimum >= 4*score >= 2*g.number_of_edges()+len(g)-1+reward
    assert len(marks)<=3*reward
    exact_order(g,marks)
    return len(steps)


def reduction_checks(rng):
    groups = steps = 0
    for n in range(2,5):
        pairs = list(combinations(range(1,n+1),2))
        for labels in product(range(3),repeat=len(pairs)):
            g = nx.Graph()
            g.add_nodes_from(range(1,n+1))
            g.add_edges_from((u,v,{'parity':a-1}) for (u,v),a in zip(pairs,labels) if a)
            if nx.is_connected(g):
                steps += verify_graph(g)
                groups += 1
    for n in (5,6,7,8):
        for _ in range(32):
            g=nx.random_labeled_tree(n,seed=rng)
            g=nx.relabel_nodes(g,{v:v+1 for v in g})
            for u,v in combinations(g,2):
                if rng.randrange(3)==0:
                    g.add_edge(u,v)
            for u,v in g.edges:
                g[u][v]['parity']=rng.randrange(2)
            steps+=verify_graph(g)
            groups+=1
    return groups,steps


def extension_checks():
    examples = [
        (1,(1,2,3),(),3,[(1,2,0),(2,3,0),(1,3,0),(1,4,0),(2,5,1),(4,5,1)]),
        (2,(1,2,3),(4,5),2,[(1,2,0),(2,3,0),(1,3,0),(1,4,1),(4,5,1),(2,6,0),(6,7,1)]),
        (3,(1,2),(),2,[(1,2,1),(1,3,1),(2,3,1),(1,4,1),(3,4,0),(4,5,0)]),
        (4,(1,2),(),4,[(1,2,1),(1,3,1),(2,3,1),(1,4,1),(2,4,0),(3,4,1),(4,5,1)]),
        (5,(),(1,2,3),0,[(u,v,1) for u,v in combinations(range(1,5),2)]+[(4,5,1),(5,6,0)]),
        (6,(1,2,3),(),1,[(1,2,1),(2,3,0),(1,4,1),(2,5,0),(3,5,1),(4,5,0)]),
        (7,(1,2),(3,4),1,[(3,4,1),(1,3,1),(1,4,1),(2,3,1),(2,4,1),(1,5,0),(2,6,1),(5,6,0)]),
    ]
    checks = 0
    for rule,marked,clique,reward,edges in examples:
        vertices = sorted({v for u,w,_ in edges for v in (u,w)})
        for switch in assignments(vertices):
            g=nx.Graph()
            for u,v,p in edges:
                g.add_edge(u,v,parity=p^switch[u]^switch[v])
            step=Step(rule,marked,antibalanced_clique(g,clique),reward)
            for outside in assignments(g.nodes-step.removed):
                reference = max(matched(g,outside|x) for x in assignments(step.removed))
                word=outside.copy()
                extend(g,step,word)
                assert matched(g,word)==reference
                checks+=1
    return checks


def subdivision_and_rounding(rng):
    scores = cells = 0
    for s in range(1,513):
        allowed = (3*s-1)//32
        target = 2*(s-2*allowed-1)
        for mono in range(s+1):
            assert (2*(s-mono)>=target) == (mono//2<=allowed)
            cells += 1
    for _ in range(72):
        rows = [(1,-2,3), (2,-1,4), tuple(rng.choice((-1,1))*v for v in (2,3,4))]
        if rng.randrange(2):
            rows.append(tuple(rng.choice((-1,1))*v for v in (1,2,3)))
        g,p = signed_graph(rows)
        for raw in assignments(range(1,5)):
            mono = sum(len({raw[abs(a)]^(a<0) for a in row})==1 for row in rows)
            cut = signed_pair_count(rows,raw)
            assert cut==2*(len(rows)-mono)
            assert literal_score(rows,raw)+literal_score(rows,{v:1-b for v,b in raw.items()})==mono
            assert max(matched(g,raw|z) for z in assignments(v for v in g if v<0))==cut+p
            scores+=1
    return scores,cells


def steiner_tree(cells, connectors):
    """A tree of disjoint 13-site blocks. Each port is used by at most one connecting row."""
    triples = [(1+(i+u)%13,1+(i+v)%13,1+(i+w)%13)
               for i in range(13) for u,v,w in ((0,1,4),(0,2,7))]
    assert len({tuple(sorted((a,b))) for row in triples for a,b in combinations(row,2)})==78
    inside = [tuple(tuple(13*j+v for v in row) for row in triples) for j in range(cells)]
    three = cells-1-connectors
    assert three>=0 and 2*connectors-cells+1>=0
    ports = [list(range(13*j+1,13*j+14)) for j in range(cells)]
    joins = []
    head, fresh = 0,13*cells+1
    for j in range(connectors):
        nxt = head+(2 if j<three else 1)
        edge = [ports[head].pop(),ports[head+1].pop()]
        if j<three:
            edge.append(ports[nxt].pop())
        else:
            edge.append(fresh)
            fresh+=1
        joins.append(tuple(edge))
        head=nxt
    assert head==cells-1
    return inside,joins


def hidden_signs(inside,joins,labels):
    planted = {13*j+v:labels[j] for j in range(len(inside)) for v in range(1,14)}
    rows = [tuple((1 if labels[j] else -1)*v for v in row) for j,b in enumerate(inside) for row in b]
    for row in joins:
        for v in row:
            planted.setdefault(v,1)
        sign = 1 if planted[row[0]] else -1
        rows.append(tuple(sign*v for v in row))
    assert literal_score(rows,planted)==0
    return tuple(rows),planted


def pair_tables(rows):
    return tuple(tuple((min(abs(a),abs(b)),max(abs(a),abs(b)),(a<0)^(b<0))
                       for a,b in combinations(row,2)) for row in rows)


def steiner_controls(rng):
    inside,joins=steiner_tree(5,2)
    cases=0
    for x in assignments(range(1,14)):
        mono=sum(len({x[v] for v in row})==1 for row in inside[0])
        ones=sum(x.values())
        assert mono==26-ones*(13-ones)//2 and mono>=5
        cases+=1
    template=pair_tables(tuple(r for b in inside for r in b)+tuple(joins))
    for labels in product((0,1),repeat=5):
        rows,plant=hidden_signs(inside,joins,labels)
        assert pair_tables(rows)==template
        assert steiner_block_word(rows)==plant
        cases+=len(rows)
    # Independent common block flips have mean at least 5t/2 for EVERY fixed candidate.
    for _ in range(24):
        raw={v:rng.randrange(2) for v in range(1,66)}
        vals=[]
        for labels in product((0,1),repeat=5):
            rows,_=hidden_signs(inside,joins,labels)
            vals.append(literal_score(rows[:130],raw))
        assert sum(vals)>=len(vals)*25//2
        cases+=len(vals)
    inside,joins=steiner_tree(31,15)
    rows,_=hidden_signs(inside,joins,[rng.randrange(2) for _ in inside])
    native=0
    for decorated in (False,True):
        printed,_=transformed([r for block in print_native(rows,decorated)[2] for r in block],rng)
        word=steiner_printed_word(printed)
        assert set(word)=={abs(a) for r in printed for a in r} and literal_score(printed,word)==0
        native+=len(printed)
    return cases,native


def native_rows(rows, rng):
    total=0
    for decorated in (False,True):
        original=tuple(r for block in print_native(rows,decorated)[2] for r in block)
        shuffled,_=transformed(original,rng)
        physical,out=construct_printed(shuffled)
        assert literal_score(shuffled,physical)==out.failures
        assert 32*out.failures < 3*len(rows)
        total+=len(shuffled)
    return total


def sharp_boundary(rng):
    # With t=6j and b=4j the pair optimum gives exactly the verifier threshold in mean.
    j=2
    inside,joins=steiner_tree(6*j,4*j)
    positive=tuple(r for b in inside for r in b)+tuple(joins)
    g,repeats=signed_graph(positive)
    cut,marks,_=cut_decomposition(g)
    assert not repeats and not marks and matched(g,cut)==42*len(inside)+2*len(joins)
    mono=[i for i,r in enumerate(positive) if len({cut[v] for v in r})==1]
    assert len(mono)==5*len(inside)
    planted={}
    for block in inside:
        names=sorted({v for r in block for v in r})
        one=next(z for z in assignments(names)
                 if all(len({z[v] for v in r})>1 for r in block if len({cut[v] for v in r})==1))
        planted.update(one)
    for r in joins:
        for v in r:
            planted.setdefault(v,1)
    hostile={i:(cut[positive[i][0]]==0) for i in mono[:len(mono)//2]}
    hostile.update({i:(cut[positive[i][0]]==1) for i in mono[len(mono)//2:]})
    rows=[]
    for i,r in enumerate(positive):
        pos=hostile[i] if i in hostile else any(planted[v] for v in r)
        rows.append(tuple(v if pos else -v for v in r))
    assert pair_tables(rows)==pair_tables(positive) and literal_score(rows,planted)==0
    threshold=3*len(rows)//32
    assert 32*threshold==3*len(rows)
    assert literal_score(rows,cut)==literal_score(rows,{v:1-b for v,b in cut.items()})==threshold
    result=construct(rows)
    assert (result.mode,result.failures,result.parameter,result.marked,result.width)==('exact',0,8,0,13)
    native=native_rows(rows,rng)
    # At eight occurrences the two signings have identical signed pairs, opposite native promises.
    corners=[tuple(sign*(v+1) for v,sign in enumerate(s)) for s in product((-1,1),repeat=3)]
    yes=[tuple(-a for a in row) if sum(a<0 for a in row)%2 else row for row in corners]
    assert pair_tables(yes)==pair_tables(corners)
    assert construct(corners).mode=='exact' and construct(corners).failures==1
    assert construct(yes).failures==0
    for d in (False,True):
        p=tuple(r for bs in print_native(corners,d)[2] for r in bs)
        p,_=transformed(p,rng)
        word,out=construct_printed(p)
        assert literal_score(p,word)==out.failures==1
        native+=len(p)
    return len(rows),threshold,result.width,native


def growing_short_cycles(rng):
    reports=[]
    for q in (17,37,127):
        rows=tuple(tuple(a*rng.choice((-1,1)) for a in (1+i,1+q+(i+d)%q,1+2*q+(i+2*d)%q))
                   for i in range(q) for d in range(6))
        graph,p=signed_graph(rows)
        assert len(graph)==3*q and p==0 and set(dict(graph.degree()).values())=={12}
        # Rows (i,1), (i,2), (i+2,0) have distinct A, C and B intersections.
        cycle = [set(map(abs,rows[j])) for j in (1,2,12)]
        common = [left & right for left,right in combinations(cycle,2)]
        assert all(len(z)==1 for z in common) and len(set.union(*common))==3
        result=construct(rows)
        assert result.mode=='cut' and 32*result.failures<3*len(rows)
        native=native_rows(rows,rng) if q in (17,127) else 0
        reports.append((len(graph),len(rows),result.failures,native))
    return reports


def query_controls():
    inside,joins=steiner_tree(5,2)
    atoms=0
    for q in range(6):
        for labels in product((0,1),repeat=5):
            rows,_=hidden_signs(inside,joins,labels)
            histogram=Counter()
            for ori in product((0,1),repeat=5-q):
                word=steiner_cap_word(len(inside),joins,labels[:q],ori)
                scores=[literal_score(rows[26*i:26*i+26],word) for i in range(5)]
                assert all(x in (0,5) for x in scores) and sum(scores[:q])==0
                assert literal_score(rows,word)==sum(scores)
                histogram[sum(scores)]+=1
                atoms+=1
            assert histogram=={5*j:comb(5-q,j) for j in range(6-q)}
    # Each adaptive query reveals at most one indexed bit, including connector orientations.
    adaptive=0
    labels=list(product((0,1),repeat=5))
    for schedule in range(24):
        bins={}
        for bits in labels:
            rows,_=hidden_signs(inside,joins,bits)
            trace=[]
            for index in range(3):
                pos=(schedule+33*index+sum((j+2)*a*97 for j,a in enumerate(trace)))%len(rows)
                trace.append(int(rows[pos][0]>0))
            bins.setdefault(tuple(trace),[]).append(bits)
        for values in bins.values():
            unknown=[i for i in range(5) if len({x[i] for x in values})>1]
            assert len(unknown)>=2 and len(values)==1<<len(unknown)
            adaptive+=1
    return atoms,adaptive


def block_deficit(rng):
    controls=0
    for _ in range(400):
        g=nx.Graph()
        g.add_node(0)
        for _ in range(rng.randrange(1,22)):
            size=rng.randrange(2,13)
            eligible=[v for v in g if g.degree(v)+size-1<=12]
            if eligible:
                sites=[rng.choice(eligible)]+list(range(len(g),len(g)+size-1))
                g.add_edges_from(combinations(sites,2))
        for keep in (list(g),[v for v in g if rng.randrange(5)]):
            h=g.subgraph(keep)
            deficit=sum(12-d for _,d in h.degree())
            assert 5*len(h)<=6*deficit
            controls+=1
    return controls


if __name__=='__main__':
    rng=Random(61307)
    print('Connected signed graphs and reductions',reduction_checks(rng),flush=True)
    print('Exact reversed signed-rule extensions',extension_checks(),flush=True)
    print('Duplicate-edge scores and strict thresholds',subdivision_and_rounding(rng),flush=True)
    print('Steiner occupations and hidden-sign records',steiner_controls(rng),flush=True)
    print('Strict sign-blind boundary and original scores',sharp_boundary(rng),flush=True)
    print('Growing six-occurrence cyclic sources',growing_short_cycles(rng),flush=True)
    print('Fixed-sign query atoms and adaptive transcripts',query_controls(),flush=True)
    print('Clique-forest deficit inequalities',block_deficit(rng),flush=True)
