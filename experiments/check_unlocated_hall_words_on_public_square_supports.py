"""Compare the compiled positive rails with all small matchings, arbitrary guesses, and raw SAT."""

from collections import Counter
from itertools import combinations
from random import Random

from check_bracketing_matching_and_hall_words_on_positive_permissions import present_cross
from check_hall_words_from_a_public_library_of_matching_guesses import outside_columns
from check_named_hall_cliques_on_positive_cross_permissions import read
from check_named_hall_cuts_with_one_unmatched_pair import full_matchings, legal
from check_shared_negations_on_matching_products import pack
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList
from hall_words_from_unlocated_matchings_in_public_squares import block_reference_failures, square_cut
from naming_hall_cuts_with_one_unmatched_pair import unnamed_cut, zero_gated_native
from width_three_consequences_of_numbered_clique_panels import NumberedCliqueInput


def squares(n):
    return tuple(((i,i+1),(i,i+1)) for i in range(0,n-1,2))


def references(n, perfect):
    # Every (n−1)-matching has a unique permutation completion in the complete host.
    return [(p ^ (1 << e), e//n, e%n) for p in perfect for e in range(n*n) if p >> e & 1]


def mixed_search(n,x,back,sources):
    left = sources
    while True:
        right = ((1 << n)-1) ^ outside_columns(n,x,left)
        following = left | sum(1 << i for i in range(n) if (back >> (i*n)) & right)
        if following == left:
            return left,right
        left = following


def census(n,blocks):
    top = (1 << (n*n))-1
    shore = (1 << n)-1
    host = sum(1 << (n*i+j) for rows,cols in blocks for i in rows for j in cols)
    perfect = full_matchings(n)
    near = references(n,perfect)
    hosted = [(g,r,j) for g,r,j in near if not g & ~host]
    clauses = square_cut(n,blocks)
    c = GateList(n*n)
    shape = block_reference_failures(c,n,blocks)
    assert not c.inversions
    assert clauses.circuit.ops.count(2) == len(clauses.circuit.inversions) == (n-1).bit_length()
    assert all(g > clauses.decision for g in clauses.circuit.inversions)
    # Compare every local bit pattern, including those outside the support promise.
    cells = [e for e in range(n*n) if host >> e & 1]
    local = [sum(1 << e for i,e in enumerate(cells) if k >> i & 1) for k in range(1 << len(cells))]
    values = c.evaluate(pack([top^x for x in local],n*n),(1 << len(local))-1)
    groups = {}
    for k,x in enumerate(local):
        live = [(g,r,j) for g,r,j in hosted if not g & ~x]
        sources = sum(1 << r for r in {r for _,r,_ in live})
        sinks = sum(1 << j for j in {j for _,_,j in live})
        back = 0
        for g,_,_ in live:
            back |= g
        assert [read(entry,values,k) for entry in shape] == [shore^sources,shore^sinks,top^back]
        if live:
            groups[x] = sources,sinks,back,len(live)

    masks = [x for x in range(top+1) if (x & host) in groups]
    kinds = Counter()
    for start in range(0,len(masks),256):
        batch = masks[start:start+256]
        values = clauses.circuit.evaluate(pack([top^x for x in batch],n*n),(1 << len(batch))-1)
        for k,x in enumerate(batch):
            sources,sinks,back,candidates = groups[x&host]
            a,b = mixed_search(n,x,back,sources)
            full = any(not p & ~x for p in perfect)
            assert bool(b&sinks) == full
            expected = 0
            if not full:
                exposed = sum(1 << i for i in {r for g,r,_ in near if not g & ~x})
                assert a == exposed and a.bit_count() == b.bit_count()+1
                expected = a | ((shore^b) << n)
                assert legal(n,top^x,expected)
            assert read([w[0] for w in clauses.vertices],values,k) == expected
            assert read([w[1] for w in clauses.vertices],values,k) == (((1 << (2*n))-1)^expected if expected else 0)
            assert ((values[clauses.decision] >> k) & 1) == int(not full)
            _, all_edges_b = mixed_search(n,x,x&host,sources)
            kinds["unfiltered wrong sign"] += int(bool(all_edges_b&sinks) != full)
            kinds["perfect" if full else "deficient"] += 1
            kinds["multiple references"] += int(candidates > 1)
            kinds["both free sites ambiguous"] += int(sources.bit_count()>1 and sinks.bit_count()>1)
            if n == 4 and host == 52275 and x == 7191:
                assert (candidates,sources,sinks,back,a,b,all_edges_b,expected)==(2,8,12,3090,10,1,15,234)
    print("Square support, optional inputs, observed support patterns, promised masks, "
          "reference ambiguity, true decisions, entries and NOTs", n,host,len(local),len(masks),
          dict(kinds),len(clauses.circuit.ops),len(clauses.circuit.inversions),flush=True)


def rectangle(n, rows, cols):
    return sum(1 << (n*i+j) for i in rows for j in cols)


def blind_library(h):
    n = 2*h+1
    cuts = []
    planted = set()
    for rows in range(1 << h):
        for cols in range(1 << h):
            a = [2*i+((rows>>i)&1) for i in range(h)]+[n-1]
            b = [2*i+((cols>>i)&1) for i in range(h)]+[n-1]
            cuts.append(rectangle(n,a,b))
            # Each active 2x2 forbids one cell, forcing one of the two permutations.
            g = 0
            for i in range(h):
                r,j = a[i], b[i]
                g |= (1 << (n*r+(j^1))) | (1 << (n*(r^1)+j))
            planted.add(g)
    assert len(planted) == 1 << h
    assert all(sum(not g&cut for g in planted)==1 for cut in cuts)
    sizes = Counter(sum(not g&cut for cut in cuts) for g,_,_ in references(n,full_matchings(n)))
    assert max(sizes) == 1 << h and len(cuts) == (1 << h)**2
    print("Maximal negatives, arbitrary global guesses, maximum covered, sharp library size",
          n,len(cuts),sum(sizes.values()),max(sizes),len(planted),flush=True)


def growing(n):
    blocks = squares(n)
    p = square_cut(n,blocks)
    rng = Random(32770+n)
    masks = []
    expected = []
    for trial in range(26):
        a,b = [],[]
        for rows,cols in blocks:
            a.append(rows[rng.randrange(2)])
            b.append(cols[rng.randrange(2)])
        if n%2:
            a.append(n-1)
            b.append(n-1)
        else:
            a.append(a[trial%len(blocks)]^1)
        cut = rectangle(n,a,b)
        # This is raw positive Y, the complete original missing graph is the complement.
        masks.append(cut)
        expected.append(sum(1 << i for i in a) | sum(1 << (n+j) for j in b))
        masks.append(cut ^ (cut & -cut))
        expected.append(0)
    y = p.circuit.evaluate(pack(masks,n*n),(1 << len(masks))-1)
    assert [read([pair[0] for pair in p.vertices],y,k) for k in range(len(masks))] == expected
    assert p.circuit.ops.count(2) == (n-1).bit_length()
    old_entries = None
    if n <= 7:
        old = unnamed_cut(n)
        previous = old.circuit.evaluate(pack(masks,n*n),(1 << len(masks))-1)
        assert [read([pair[0] for pair in old.vertices],previous,k) for k in range(len(masks))] == expected
        old_entries = len(old.circuit.ops)
    print("Growing side, controls, entries, NOTs, factorial comparator entries",
          n,len(masks),len(p.circuit.ops),len(p.circuit.inversions),old_entries,flush=True)


def native():
    n = 4
    source = square_cut(n,squares(n))
    names = tuple(combinations(range(2*n+2),2))
    even = PermissionHost(2*n+2,n+1)
    # One off-square edge added to X makes it perfect without changing any reference input.
    pair = []
    for x in (7191,7255):
        y = ((1 << (n*n))-1)^x
        graph = tuple(int(present_cross(i,j,n,y)) for i,j in names)
        rows = [*even.clauses,*even.printed_permissions(graph)]
        Random(49079).shuffle(rows)
        data = NumberedCliqueInput(rows)
        recovered = sum(1 << (n*i+j-n) for (i,j),v in zip(names,data.graph,strict=True)
                        if i<n<=j<2*n and v)
        assert recovered == y
        pair.append((recovered,rows))

    inputs = pack([y for y,_ in pair],n*n)
    even_wires = zero_gated_native(source,even)
    values = source.circuit.evaluate(inputs,3)
    words = [bytearray(values[w] >> k & 1 for w in even_wires) for k in (0,1)]
    outputs = [read([w[0] for w in source.vertices],values,k) for k in (0,1)]
    assert outputs == [234,0] and not any(words[1])
    assert words[0] == even.lift({i+1 for i in range(2*n) if 234 >> i & 1}) + bytes(3*len(even.permissions))

    def fails(word, rows):
        return sum(not any(word[abs(lit)] == (lit > 0) for lit in row) for row in rows)

    stamped = [fails(words[0],rows) for _,rows in pair]
    naive_failures = fails(words[1],pair[0][1])
    assert stamped == [0,1] and naive_failures > 0
    odd = PermissionHost(2*n+1,n+1)
    odd_wires = zero_gated_native(source,odd)
    odd_values = source.circuit.evaluate(inputs,3)
    graph = tuple(int(present_cross(i,j,n,pair[0][0])) for i,j in combinations(range(2*n+1),2))
    odd_rows = [*odd.clauses,*odd.printed_permissions(graph)]
    odd_word = bytearray(odd_values[w] & 1 for w in odd_wires)
    assert not fails(odd_word,odd_rows)
    assert source.circuit.ops.count(2) == 2
    print("Native original masks 7191/7255, named words, even/odd Sat sizes, actual/stale losses, "
          "unfiltered zero-word loss",outputs,(len(pair[0][1]),len(odd_rows)),stamped,naive_failures,flush=True)


if __name__ == "__main__":
    for side in range(1,5):
        census(side,squares(side))
    census(3,(((2,0),(1,2)),((1,),(0,))))
    for width in range(1,4):
        blind_library(width)
    for side in (5,7,12,19):
        growing(side)
    native()
