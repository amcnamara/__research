"""Read only actual permissions for the flow, SAT, and exhaustive choice controls."""

from collections import Counter
from itertools import combinations, permutations, product

import networkx as nx
import z3

from blind_hall_coverage_on_a_fixed_square_support import square_blocks
from blind_square_completions_on_components_of_four_vertices import (
    ForestSquareCover, edge_mask, missing_edges, square_completion,
)
from check_blind_coverage_on_length_only_square_hosts import YES, NO, cut_cells
from check_named_hall_cuts_with_one_unmatched_pair import legal
from packed_words_on_fixed_half_clique_permissions import packed_native_word, literal_loss
from disjoint_switches_for_almost_regular_half_clique import addressed_permission


def host_guesses(n, blocks):
    return [edge_mask(n, ((i,j) for (rs,_),p in zip(blocks,orders,strict=True)
                          for i,j in zip(rs,p,strict=True)))
            for orders in product(*(permutations(cs) for _,cs in blocks))]


def verify(n, y, g, word, blocks):
    pairs = tuple(missing_edges(n, ((1 << n**2)-1) ^ g))
    assert len(pairs) == len({i for i,_ in pairs}) == len({j for _,j in pairs}) == n-1
    assert all(any(i in rs and j in cs for rs,cs in blocks) for i,j in pairs)
    assert legal(n, y & ~g, word)


def exhaust_small(n):
    blocks = tuple(((i,i+1),(i,i+1)) for i in range(0,n-1,2))
    guesses = host_guesses(n,blocks)
    cuts = [cut_cells(n,sum(1 << i for i in S)) for S in combinations(range(2*n),n+1)]
    compatible = [(c,[g for g in guesses if not g&c]) for c in cuts]
    compatible = [(c,gs) for c,gs in compatible if gs]
    counts, bare_signs = Counter(), Counter()
    full = (1 << n**2)-1
    for exposed in range(n):
        rows = sorted(set(range(n))-{exposed})
        for cols in permutations(range(n),n-1):
            base = edge_mask(n,zip(rows,cols,strict=True))
            directions = tuple(permutations(range(n-1),2))
            for k in range(1+(n-1)//2):
                for links in combinations(directions,k):
                    if len({i for pair in links for i in pair}) != 2*k:
                        continue
                    raw = base | edge_mask(n, ((rows[i],cols[j]) for i,j in links))
                    can = any(not c & raw for c,_ in compatible)
                    result = square_completion(n,full^raw,blocks=blocks)
                    assert can == (result is not None)
                    if result:
                        verify(n,full^raw,*result,blocks)
                    counts[k,can] += 1
                    if k == 0:
                        by_flow = square_completion(n,full^raw,blocks=blocks,use_bare_path=False)
                        assert can == (by_flow is not None)
                        if by_flow:
                            verify(n,full^raw,*by_flow,blocks)
                        bare_signs[can] += 1
    assert bare_signs[True] and bare_signs[False]
    print("All labelled bare matchings and disjoint extra arcs, indexed by number and existence",
          n, sorted(counts.items()), flush=True)


def raw_sat(n, y, blocks):
    """An independent verifier with one actual Boolean matching choice per physical square."""
    rows = [z3.Bool('r%d'%i) for i in range(n)]
    cols = [z3.Bool('c%d'%i) for i in range(n)]
    choices = [z3.Bool('swap%d'%i) for i in range(len(blocks))]
    solved = z3.Solver()
    solved.add([z3.Or(z3.Not(rows[i]),z3.Not(cols[j])) for i,j in missing_edges(n,y)])
    sr = set(range(n))
    sc = set(range(n))
    for choice,(rs,cs) in zip(choices,blocks,strict=True):
        sr.difference_update(rs)
        sc.difference_update(cs)
        for a,i in enumerate(rs):
            solved.add(rows[i] != z3.If(choice,cols[cs[1-a]],cols[cs[a]]))
    r, = sr
    c, = sc
    solved.add(rows[r],cols[c])
    status = solved.check()
    if status == z3.unsat:
        return None
    assert status == z3.sat
    model = solved.model()
    def bit(x):
        return int(z3.is_true(model.eval(x,model_completion=True)))
    g = edge_mask(n, ((r,cs[a^bit(ch)]) for ch,(rs,cs) in zip(choices,blocks,strict=True)
                      for a,r in enumerate(rs)))
    word = sum(bit(x) << i for i,x in enumerate(rows+cols))
    verify(n,y,g,word,blocks)
    return g,word


def physical_scores(n, states, selected, vertices):
    """Emit the entire first word; replay every changed original permission packet on it."""
    edges = tuple(combinations(range(vertices),2))
    def enabled(y,i,j):
        return j < 2*n and (i >= n or j < n or bool(y >> (n*i+j-n) & 1))
    allowed = [enabled(states[0],i,j) for i,j in edges]
    denied = {e for on,e in zip(allowed,edges,strict=True) if not on}
    subset = [i for i in range(2*n) if selected >> i & 1]
    word, size, base = packed_native_word(vertices,subset,denied,target=n+1)
    costs = []
    for y in states:
        cost = base
        for k,(i,j) in enumerate(edges):
            new = enabled(y,i,j)
            if new != allowed[k]:
                both = i in subset and j in subset
                old_packet = addressed_permission(vertices,k,allowed[k],both)[1]
                new_packet = addressed_permission(vertices,k,new,both)[1]
                cost += literal_loss(new_packet,word)-literal_loss(old_packet,word)
        direct = (cut_cells(n,selected) & ~y).bit_count()
        assert cost == direct
        costs.append(cost)
    print("Complete original named word, layouts and costs",n,vertices,word.sites,size,costs,flush=True)
    return costs


def small_signed():
    n = 9
    blocks = square_blocks(1)
    gs = host_guesses(n,blocks)
    # In diagonal coordinates the two holes are now row 0 and column 4.
    row = {0:8,8:0}
    col = {4:8,8:4}
    def raw(arcs):
        return edge_mask(n, ((row.get(i,i),col.get(j,j)) for i,j in
                             [*((i,i) for i in range(8)),*arcs]))
    full = (1 << n**2)-1
    variants = [(),((0,1),),((2,4),),((0,1),(2,4))]
    ys = [full ^ raw(a) for a in variants]
    cuts = [(cut_cells(n,w),w) for S in combinations(range(2*n),n+1)
            for w in [sum(1 << i for i in S)]]
    choices = [tuple(h for h,g in enumerate(gs) if any(not cut & ((full^y)|g) for cut,_ in cuts))
               for y in ys]
    assert [len(x) for x in choices] == [16,16,4,0]
    assert choices[2] == (12,13,14,15)
    for y,opts in zip(ys,choices,strict=True):
        answer = square_completion(n,y)
        assert bool(opts) == bool(answer)
        if answer:
            verify(n,y,*answer,blocks)
    g, selected = square_completion(n,ys[2])
    easy = (1 << n)-1 | (1 << (n+col[8]))
    states = [ys[2],ys[3],ys[2]&~g,ys[3]&~g]
    print("Side-nine individual and combined constraints, accepted host permutations",choices,flush=True)
    for vertices in (2*n+1,2*n+2):
        assert physical_scores(n,states,selected,vertices) == [0,1,0,1]
        assert physical_scores(n,states,easy,vertices) == [0,0,1,1]


def public_support_cost():
    n = 5
    a = (((0,1),(0,1)),((2,3),(2,3)))
    b = (((0,1),(2,3)),((2,3),(0,1)))
    raw = edge_mask(n, ((i,i) for i in range(4)))
    y = ((1 << n*n)-1)^raw
    ga,gb = host_guesses(n,a),host_guesses(n,b)
    assert all(not (x & z) for x,z in product(ga,gb))
    for blocks in (a,b):
        verify(n,y,*square_completion(n,y,blocks=blocks),blocks)
    print("Same bare graph, two possible public supports, disjoint permissible edge sets",n,flush=True)


def unique_bare_guesses():
    tested = 0
    for h in range(1,7):
        n,tip = 2*h+1,2*h
        blocks = tuple(((2*i,2*i+1),(2*i,2*i+1)) for i in range(h))
        fixed = [(2*i+2,2*i) for i in range(h-1)]
        fixed += [(2*i+1,2*i+3) for i in range(h-1)]
        fixed += [(tip,tip-2),(tip-1,tip)]
        for switches in range(1 << h):
            def swapped(i):
                return i if i == tip else i ^ (switches >> (i//2) & 1)
            raw = edge_mask(n, ((swapped(i),j) for i,j in fixed))
            y = ((1 << n*n)-1)^raw
            unique = edge_mask(n, ((swapped(i),i) for i in range(tip)))
            answer,word = square_completion(n,y,blocks=blocks)
            assert answer == unique
            verify(n,y,answer,word,blocks)
            for g in host_guesses(n,blocks):
                joined = nx.Graph()
                joined.add_nodes_from(range(2*n))
                joined.add_edges_from((i,n+j) for i,j in missing_edges(n,y&~g))
                result = nx.bipartite.maximum_matching(joined,top_nodes=range(n))
                assert (len(result) < 2*n) == (g == unique)
                tested += 1
    print("Every reference is uniquely informative on some bare input, raw rank checks",tested,flush=True)


def all_side_three():
    n = 3
    blocks = (((0,1),(0,1)),)
    guesses = host_guesses(n,blocks)
    full = (1 << n**2)-1
    perfect = [edge_mask(n, enumerate(order)) for order in permutations(range(n))]
    near = [edge_mask(n, zip(rows,cols,strict=True)) for rows in combinations(range(n),2)
            for cols in permutations(range(n),2)]
    counts = Counter()
    for raw in range(full+1):
        if any(raw & g == g for g in perfect) or not any(raw & g == g for g in near):
            continue
        can = any(not any((raw|choice)&p == p for p in perfect) for choice in guesses)
        answer = square_completion(n,full^raw,blocks=blocks)
        assert can == (answer is not None)
        if answer:
            verify(n,full^raw,*answer,blocks)
        counts[can] += 1
    print("Every side-three rank-two raw board, including nonunique matchings",sorted(counts.items()),flush=True)


def expanded():
    f = ForestSquareCover(4)
    n = f.n
    raw = [f.permissions(c) for c in (YES,NO)]
    full = (1 << n*n)-1
    blocks = f.public_blocks
    host = edge_mask(n, ((i,j) for rs,cs in blocks for i in rs for j in cs))
    for y in raw:
        edges = tuple(missing_edges(n,y))
        graph = nx.Graph()
        graph.add_nodes_from(range(2*n))
        graph.add_edges_from((i,n+j) for i,j in edges)
        counts = Counter(map(len,nx.connected_components(graph)))
        assert counts == {1:2,2:144,4:32} and not (full^y)&host
        for vs in nx.connected_components(graph):
            sub = graph.subgraph(vs)
            assert sorted(d for _,d in sub.degree()) == {1:[0],2:[1,1],4:[1,1,2,2]}[len(vs)]
        got = nx.bipartite.maximum_matching(graph,top_nodes=range(n))
        assert edge_mask(n, ((i,got[i]-n) for i in range(n) if i in got)) == f.diagonal
    guessed, selected = raw_sat(n,raw[0],blocks)
    assert raw_sat(n,raw[1],blocks) is None
    actual = f.recover(YES,selected)
    verify(n,raw[0],*f.lift(YES,actual),blocks)
    assert (raw[0]^raw[1]).bit_count() == 4
    bare = full ^ f.diagonal
    for by_path in (False,True):
        g0,w0 = square_completion(n,bare,use_bare_path=by_path)
        verify(n,bare,g0,w0,blocks)
        assert not legal(n,raw[0]&~g0,w0) and not legal(n,raw[1]&~g0,w0)
    easy = (1 << n)-1 | (1 << (n+f.col[f.terminal]))
    states = [*raw,raw[0]&~guessed,raw[1]&~guessed]
    assert [legal(n,y,easy) for y in states] == [True,True,False,False]
    print("Four-triple source from raw pins alone, unique matching, component histogram, differing cells, recovered old word",
          n,len(edges),sorted(counts.items()),(raw[0]^raw[1]).bit_count(),actual,flush=True)
    for vertices in (2*n+1,2*n+2):
        costs = physical_scores(n,states,selected,vertices)
        assert costs[0] == costs[2] == 0 and costs[1] == costs[3] >= 1


if __name__ == "__main__":
    for n in (3,5):
        exhaust_small(n)
    all_side_three()
    public_support_cost()
    unique_bare_guesses()
    small_signed()
    expanded()
