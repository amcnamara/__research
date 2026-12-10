"""Trace every positive projection wire, reported subset, and charged Hall saturation."""

from itertools import combinations

from blind_hall_coverage_on_a_fixed_square_support import permutations_for_blocks
from check_blind_coverage_on_length_only_square_hosts import (
    all_guesses, cut_cells, native_rank_and_word,
)
from check_named_hall_cuts_with_one_unmatched_pair import legal
from check_paid_clique_prefixes_and_original_permission_words import permission_graph
from disjoint_switches_for_almost_regular_half_clique import addressed_permission
from ordinary_clique_permissions_on_a_blind_square_host import CliqueCoverage
from packed_words_on_fixed_half_clique_permissions import packed_native_word


def induced_edges(vertices, subset):
    return sum(1 << k for k,(i,j) in enumerate(combinations(range(vertices), 2))
               if subset >> i & 1 and subset >> j & 1)


def test_all(vertices, threshold):
    p = CliqueCoverage(vertices, threshold)
    n = p.n
    labels = p.permission_projection()
    source_bits = vertices*(vertices-1)//2
    source_full = (1 << source_bits)-1
    cube = (1 << (n*n))-1
    assert sorted(entry for entry in labels if isinstance(entry,int)) == list(range(1,source_bits+1))
    targets = [sum(1 << j for j in c) for c in combinations(range(vertices), threshold)]
    lifts = []
    for selected in targets:
        guess, named = p.lift_subset(selected)
        assert p.read_guess(guess) == p.read_subset(named) == selected
        assert native_rank_and_word(n,p.fixed_missing|guess) == (n-1,named)
        lifts.append((induced_edges(vertices,selected), guess, named))
    cells = [i for i,v in enumerate(labels) if isinstance(v,int)]
    optional = sum(1 << i for i in cells)
    assert len(cells) == source_bits
    constants = sum(1 << i for i,v in enumerate(labels) if v == "1")
    assert cube ^ (constants|optional) == p.fixed_missing
    easy_cut = cut_cells(n,p.easy)
    assert not easy_cut & (p.fixed_missing | optional)
    positive = 0
    rank_checks = 0
    candidate_checks = 0
    for graph in range(source_full+1):
        missing = p.missing(graph)
        raw = constants | sum((graph >> (labels[i]-1) & 1) << i for i in cells)
        assert raw == cube ^ missing
        # On each selected canonical guess the saturated word on the full graph is unique.
        # The emitted variable cells selected by that word are exactly the induced edges.
        passes = []
        for required,guess,named in lifts:
            accepted = not required & ~graph
            if graph == 0:
                assert sum(1 << k for k,(i,j) in enumerate(p.input_cells)
                           if named >> i & 1 and named >> (n+j) & 1) == required
            if vertices <= 4 or graph in (0,source_full) or graph == required:
                rank,word = native_rank_and_word(n,missing|guess)
                assert (rank == n-1) == accepted
                if accepted:
                    assert word == named and legal(n,raw,word)
                rank_checks += 1
            passes.append(accepted)
            candidate_checks += 1
        actual = any(passes)
        reference = any(all(graph >> p.edge_names.index(tuple(e)) & 1
                            for e in combinations(S,2))
                        for S in combinations(range(vertices),threshold))
        assert actual == reference
        positive += int(actual)
    if vertices <= 2:
        guesses = all_guesses(permutations_for_blocks((n-1)//8))
        for graph in range(source_full+1):
            x = p.missing(graph)
            accepted = False
            for g in guesses:
                rank,word = native_rank_and_word(n,x|g)
                if rank < n:
                    s = p.read_subset(word)
                    assert s == p.read_guess(g) and s.bit_count() == threshold
                    assert not induced_edges(vertices,s) & ~graph
                    accepted = True
            assert accepted == any(not required & ~graph for required,_,_ in lifts)
        print("All matching choices including noncanonical square choices",vertices,threshold,
              len(guesses)*(source_full+1),flush=True)
    print("Source size, target, shore, all graphs, positives, subset checks, raw matching ranks",
          vertices,threshold,n,source_full+1,positive,candidate_checks,rank_checks,flush=True)


def layout_sizes():
    for w in range(1,257):
        p = CliqueCoverage(w)
        b = w.bit_length()
        assert (p.full_adders,p.half_adders) == (w-b,b-w.bit_count())
        assert p.n == 1+24*w-8*b-8*w.bit_count()
        assert len(p.input_cells) == len(set(p.input_cells)) == w*(w-1)//2
    p = CliqueCoverage(3,side=65)
    for s in (3,5,6):
        g,w = p.lift_subset(s)
        assert native_rank_and_word(p.n,p.missing(7)|g) == (p.n-1,w)
    print("Exact side and all adder counts through old side 256; padded side 65",flush=True)


def actual_print():
    # Deleting the only edge of a 2-clique in the three-vertex half-clique problem.
    p = CliqueCoverage(3)
    n = p.n
    g,word = p.lift_subset(3)
    assert p.read_guess(g) == p.read_subset(word) == 3
    source = (1,0)
    raw = [p.missing(x) for x in source]
    assert (raw[0]^raw[1]).bit_count() == 1
    saturated = [x|g for x in raw]
    assert [native_rank_and_word(n,x)[0] for x in saturated] == [n-1,n]
    for vertices in (2*n+1,2*n+2):
        edge_names = tuple(combinations(range(vertices),2))
        results = []
        for missing in [*raw,*saturated]:
            denied = {e for e in edge_names if e[1] >= 2*n or
                      (e[0] < n <= e[1] and missing >> (n*e[0]+e[1]-n) & 1)}
            tail = [row for k,e in enumerate(edge_names)
                    for row in addressed_permission(vertices,k,e not in denied,False)[1]]
            decoded,_ = permission_graph(tail,len(edge_names))
            inferred = sum(1 << (n*i+j-n) for k,(i,j) in enumerate(edge_names)
                           if i<n<=j<2*n and not decoded >> k & 1)
            assert inferred == missing
            chosen = [i for i in range(2*n) if word >> i & 1]
            physical,rows,cost = packed_native_word(vertices,chosen,denied,target=n+1)
            results.append(cost)
        assert results == [0,1,0,1]
        assert all(not cut_cells(n,p.easy) & m for m in raw)
        print("HALF-CLIQUE one-edge edit, old selected subset 3, original layout, complete sites and clauses, losses",
              vertices,physical.sites,rows,results,flush=True)


if __name__ == "__main__":
    # Derive all possible cardinalities on the odd and even old hosts, including 0 and w.
    for w in range(1,5):
        for k in range(w+1):
            test_all(w,k)
    for w in (5,6):
        test_all(w,(w+1)//2)
    layout_sizes()
    actual_print()
