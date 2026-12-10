"""Exhaust all saturation choices on two proper inputs and score the original half-clique words."""

from collections import Counter
from hashlib import sha256
from itertools import combinations, product

import numpy as np

from blind_hall_coverage_on_a_fixed_square_support import (
    decode_cover, easy_word, encode, extend_cover, permutations_for_blocks, recover_scopes, square_blocks,
)
from check_named_hall_cliques_on_positive_cross_permissions import read
from check_named_hall_cuts_with_one_unmatched_pair import legal
from check_paid_clique_prefixes_and_original_permission_words import permission_graph
from check_shared_negations_on_matching_products import pack
from check_the_thirty_third_hall_run_on_numbered_permissions import OriginalRows
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from disjoint_switches_for_almost_regular_half_clique import addressed_permission
from hall_words_from_unlocated_matchings_in_public_squares import square_cut
from packed_words_on_fixed_half_clique_permissions import packed_native_word


NO = ((0,1,2), (0,1,3), (0,2,3), (1,2,3))
YES = (*NO[:3], (1,2,4))


def local_truth():
    for bits in product((0,1), repeat=4):
        good = []
        for order1,order2 in product(((0,1),(1,0)), repeat=2):
            ok = all(bits[i] <= bits[2+order1[i]] and bits[2+i] <= bits[order2[i]]
                     for i in range(2))
            if ok:
                good.append((order1,order2))
        expected = 0
        if bits[0]+bits[1] == bits[2]+bits[3]:
            expected = 1 if bits[0]+bits[1] == 1 else 4
        assert len(good) == expected
    print("Reciprocal square choices against all Boolean valuations", 64, flush=True)


def all_guesses(options):
    graphs = [0]
    for choices in options:
        graphs = [g | x for g in graphs for x in choices]
    return graphs


def reached(starts, rows):
    seen = starts
    pending = starts
    while pending:
        bit = pending & -pending
        pending ^= bit
        new = rows[bit.bit_length()-1] & ~seen
        seen |= new
        pending |= new
    return seen


def native_rank_and_word(n, missing):
    """Use just the actual cells and the known ordinary diagonal, independently of all clauses."""
    shore = (1 << n) - 1
    terminal = 1 << (n-1)
    rows = [(missing >> (n*i)) & shore for i in range(n)]
    # The two different terminal vertices are kept separate. Reaching its column augments.
    sinks = sum(1 << i for i,r in enumerate(rows) if r & terminal)
    left = reached(terminal,rows)
    if left & sinks:
        return n,0
    neighbors = 0
    for i,row in enumerate(rows):
        if left >> i & 1:
            neighbors |= row
    word = left | ((shore ^ neighbors) << n)
    assert legal(n, ((1 << (n*n))-1)^missing, word)
    return n-1,word


def cut_cells(n,word):
    left = word & ((1 << n)-1)
    right = word >> n
    return sum(right << (i*n) for i in range(n) if left >> i & 1)


def cover_words(clauses):
    variables = sorted({v for clause in clauses for v in clause})
    for values in product((0,1),repeat=len(variables)):
        assignment = dict(zip(variables,values,strict=True))
        if all(sum(assignment[v] for v in c) == 1 for c in clauses):
            yield assignment


def compare_source(clauses):
    n,x = encode(clauses)
    options = permutations_for_blocks(len(clauses))
    support = 0
    for a,b in options:
        support |= a | b
    assert not support & x
    easy = easy_word(len(clauses))
    assert native_rank_and_word(n,x) == (n-1,easy)
    cuts = cut_cells(n,easy)
    truth = Counter()
    chosen = {}
    canonical = recover_scopes(n,x)
    assert encode(canonical) == (n,x)
    for assignment in cover_words(clauses):
        g,word = extend_cover(clauses,assignment)
        assert not g & ~support and native_rank_and_word(n,x|g) == (n-1,word)
        assert decode_cover(clauses,word) == assignment
        truth[word] = 4**sum(assignment[z] for _,_,z in clauses)
        chosen[word] = g
    observed = Counter()
    for guess in all_guesses(options):
        assert (guess & cuts).bit_count() == len(clauses)
        rank,word = native_rank_and_word(n,x|guess)
        if rank < n:
            assert recover_scopes(n,x|guess) == canonical
            decode_cover(clauses,word)
            decode_cover(canonical,word)
            observed[word] += 1
    assert observed == truth
    print("Original triples, all allowed guesses, informative choices per actual named word",
          clauses, 1 << len(options), sorted(observed.items()), flush=True)
    return x,chosen


def split_signs():
    n, _ = encode(YES)
    x, good = compare_source(YES)
    y, none = compare_source(NO)
    assert not none and len(good)==1
    word,g = next(iter(good.items()))
    assert easy_word(4) not in good
    assert native_rank_and_word(n,y|g) == (n,0)
    assert x != y and (x^y).bit_count() == 3
    masks = [x,y,x|g,y|g]
    old = square_cut(n,square_blocks(4))
    top = (1 << (n*n))-1
    v = old.circuit.evaluate(pack([top^h for h in masks],n*n),15)
    named = [read([a for a,_ in old.vertices],v,k) for k in range(4)]
    assert named == [(1 << (2*n))-1]*2 + [word,0]
    assert len(old.circuit.inversions) == (n-1).bit_length()
    print("Installed square reader on original YES/NO, then paid chosen saturation of each",
          named, len(old.circuit.ops), len(old.circuit.inversions), flush=True)
    return n,masks,word


def signed_source(n,masks,word):
    easy = easy_word(4)
    for vertices in (2*n+1,2*n+2):
        # The printer uses all public clique edges and isolates. Its tail selects one sign per edge.
        target = n+1
        all_edges = tuple(combinations(range(vertices),2))
        def absent(x):
            return {(i,j) for i,j in all_edges if j >= 2*n
                    or (i < n <= j and x >> (n*i+j-n) & 1)}
        denied = [absent(x) for x in masks]
        assert len(denied[0]^denied[1]) == 3
        for mask, forbidden in zip(masks,denied,strict=True):
            rows = [row for j,e in enumerate(all_edges)
                    for row in addressed_permission(vertices,j,e not in forbidden,False)[1]]
            actual,_ = permission_graph(rows,len(all_edges))
            missing = sum(1 << (n*i+j-n) for k,(i,j) in enumerate(all_edges)
                          if i<n<=j<2*n and not (actual >> k & 1))
            assert mask == missing and encode(recover_scopes(n,missing))[1] in masks[:2]
        layout = OriginalRows(vertices) if vertices % 2 == 0 else None
        for named, expected in ((easy,[0,0,4,4]),(word,[0,1,0,1])):
            selected = [i for i in range(2*n) if named >> i & 1]
            native, size, first_loss = packed_native_word(vertices,selected,denied[0],target=target)
            assert first_loss == expected[0]
            # The network and every private filling agree across the four files.
            # Only the eight-row signed permission packets can change.
            losses = []
            for forbidden in denied:
                _, count, cost = packed_native_word(vertices,selected,forbidden,target=target)
                assert count == size
                losses.append(cost)
            assert losses == expected
            digest = sha256(native.first+native.reps).hexdigest()[:16]
            print("Signed original and saturated files, named cells, full word sites, raw rows, losses, payload hash",
                  vertices,named,native.sites,size,losses,digest,flush=True)
            if layout is not None:
                # A second implementation traverses every actual body and permission row.
                fields = np.zeros(native.sites+1,dtype=np.uint8)
                payload = np.frombuffer(native.first+native.reps,dtype=np.uint8)
                fields[1:1+8*len(payload)] = np.unpackbits(payload,bitorder="little")
                assert layout.rows == size
                for forbidden, cost in zip(denied,losses,strict=True):
                    enabled = np.array([e not in forbidden for e in all_edges],dtype=np.uint8)
                    assert sum(layout.costs(fields,enabled)) == cost


def compare_odd_numbering():
    # Compare every bit and every loss with the original uncompressed odd printer.
    host = PermissionHost(7,4)
    selected = {0,2,4,5}
    forbidden = {(0,2),(1,3)}
    allowed = [int(e not in forbidden) for e in combinations(range(7),2)]
    rows = [*host.clauses,*host.printed_permissions(allowed)]
    word = host.lift({i+1 for i in selected})+bytes(3*len(allowed))
    compact,size,score = packed_native_word(7,selected,forbidden,target=4)
    assert size == len(rows) and len(word)==compact.sites+1
    assert all(compact[i]==bit for i,bit in enumerate(word))
    assert score == sum(not any(word[abs(v)] == (v>0) for v in row) for row in rows) == 1


if __name__ == "__main__":
    local_truth()
    compare_source(((0,1,2),))
    compare_source(((0,1,2),(1,2,0),(2,0,1)))
    side,masks,word = split_signs()
    compare_odd_numbering()
    signed_source(side,masks,word)
