"""Read dual price wires literally and compare the resulting Hall word with the original board."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random

from check_bracketing_matching_and_hall_words_on_positive_permissions import present_cross
from check_named_hall_cliques_on_positive_cross_permissions import read
from check_named_hall_cuts_with_one_unmatched_pair import full_matchings, legal
from check_shared_negations_on_matching_products import pack
from check_unlocated_hall_words_on_public_square_supports import rectangle, references
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList
from hall_words_from_unlocated_matchings_in_public_squares import square_cut
from naming_hall_cuts_with_one_unmatched_pair import unnamed_cut, zero_gated_native
from planar_reference_matchings_for_a_named_hall_word import (
    dual_obstructions, planar_cut, public_graph, punctured_obstructions,
)
from width_three_consequences_of_numbered_clique_panels import NumberedCliqueInput


def grid(height,width):
    lattice = list(product(range(height),range(width)))
    rows = [v for v in lattice if sum(v)%2 == 0]
    cols = [v for v in lattice if sum(v)%2 == 1]
    assert len(rows)==len(cols)
    positions = {p:j for j,p in enumerate(cols)}
    support = tuple((i,positions[q]) for i,(x,y) in enumerate(rows)
                    for q in ((x-1,y),(x+1,y),(x,y-1),(x,y+1)) if q in positions)
    return rows,cols,support


def punctures(n,support):
    top = (1 << (n*n))-1
    cells = [n*i+j for i,j in support]
    local = [sum(1 << e for i,e in enumerate(cells) if k>>i&1) for k in range(1 << len(cells))]
    args = pack([top^x for x in local],n*n)
    refs = references(n,full_matchings(n))
    graph = public_graph(n,support)
    comparisons = structural = present_but_blocked = 0
    for r in range(n):
        for j in range(n):
            c = GateList(n*n)
            bad, forbidden = punctured_obstructions(c,n,graph,r,j)
            assert not c.inversions
            structural += int(bad==c.one)
            values = c.evaluate(args,(1 << len(local))-1)
            possible = [m for m,a,b in refs if (r,j)==(a,b)]
            for k,x in enumerate(local):
                live = [m for m in possible if not m & ~x]
                assert ((values[bad]>>k)&1) == (not live)
                union = 0
                for m in live:
                    union |= m
                for e in cells:
                    assert ((values[forbidden.get(e,c.one)]>>k)&1) == int(not (union >> e & 1))
                    present_but_blocked += int(bool(live) and bool(x & ~union & (1 << e)))
                comparisons += len(cells)+1
    print("Punctured dual programs, local configurations, all decisions/forced-edge comparisons, "
          "impossible public minors and occupied blocked-edge cases",
          n,len(local),comparisons,structural,present_but_blocked,flush=True)


def bridge_loops():
    # The two dual loops belong to one required and one unused primal bridge.
    c = GateList(2)
    bad, forced = dual_obstructions(c,1,[(0,0,0,1),(0,0,1,0)])
    vals = c.evaluate(pack(range(4),2),15)
    assert (vals[bad], vals[forced[1]]) == (10,15)
    assert (vals[forced[0]] | vals[bad]) == 10
    assert not c.inversions
    print("Raw dual loops, base negative and unnecessary forced bridge",vals[bad],vals[forced[1]],flush=True)


def all_boards():
    n = 4
    _,_,edges = grid(2,4)
    host = sum(1 << (n*i+j) for i,j in edges)
    blocks = (((0,2),(0,2)),((1,3),(1,3)))
    square = sum(1 << (n*i+j) for rows,cols in blocks for i in rows for j in cols)
    top = (1 << (n*n))-1
    complete = full_matchings(n)
    near = references(n,complete)
    possible = [m for m,_,_ in near if not m & ~host]
    square_refs = [m for m,_,_ in near if not m & ~square]
    masks = [x for x in range(top+1) if any(not m&~x for m in possible)]
    plane, square_program, factorial = planar_cut(n,edges), square_cut(n,blocks), unnamed_cut(n)
    counts = Counter()
    for start in range(0,len(masks),256):
        batch = masks[start:start+256]
        args = pack([top^x for x in batch],n*n)
        universe = (1 << len(batch))-1
        p,s,f = [pr.circuit.evaluate(args,universe) for pr in (plane,square_program,factorial)]
        for k,x in enumerate(batch):
            word = read([w[0] for w in plane.vertices],p,k)
            opposite = read([w[1] for w in plane.vertices],p,k)
            old = read([w[0] for w in square_program.vertices],s,k)
            assert word == read([w[0] for w in factorial.vertices],f,k)
            full = any(not m & ~x for m in complete)
            assert (word==0 if full else legal(n,top^x,word))
            assert opposite == (0 if full else 255^word)
            covered = any(not m&~x for m in square_refs)
            assert not covered or old==word
            counts["perfect" if full else "Hall"]+=1
            counts["outside previous promise"]+=int(not covered)
            counts["previous wrong named word or sentinel"]+=int((old!=0) if full else not legal(n,top^x,old))
            if x==9238:
                assert (word,old,covered)==(157,255,False)
    assert plane.circuit.ops.count(2) == 2
    print("Plane ladder, all promised original masks, earlier square comparison, entries/NOTs",
          len(masks),dict(counts),len(plane.circuit.ops),plane.circuit.ops.count(2),flush=True)


def wall(b):
    rows,cols,support = grid(2*b,4*b)
    n = len(rows)+1
    row_id = {p:i for i,p in enumerate(rows)}
    col_id = {p:j for j,p in enumerate(cols)}
    fixed_rows = [n-1]
    options = []
    for x in range(0,2*b,2):
        for y in range(0,4*b,4):
            rs = [row_id[v] for v in rows if x<=v[0]<x+2 and y<=v[1]<y+4]
            cs = [col_id[v] for v in cols if x<=v[0]<x+2 and y<=v[1]<y+4]
            top_rows = [r for r in rs if rows[r][0]==x]
            fixed_rows.extend(top_rows)
            images = {tuple(sorted(j for r,j in zip(rs,order,strict=True) if r in top_rows))
                      for order in permutations(cs) if all((r,j) in support for r,j in zip(rs,order,strict=True))}
            assert len(images) == 5
            options.append(sorted(images))
    p = planar_cut(n,support)
    masks, words = [], []
    counts = Counter()
    for choice in product(*options):
        image = {j for pair in choice for j in pair}
        chosen = sorted(set(range(n))-image)
        word = sum(1 << i for i in fixed_rows) | sum(1 << (n+j) for j in chosen)
        y = rectangle(n,fixed_rows,chosen)
        # Off-rectangle one-cell distraction. The matching misses this cell as well.
        other_row = next(i for i in range(n) if i not in fixed_rows)
        extra = 1 << (n*other_row+min(image))
        assert not y & extra
        masks.extend((y,y|extra,y^(y & -y)))
        words.extend((word,word,0))
        counts[word]+=1
    assert len(counts) == 5**(b*b) and max(counts.values())==1
    assert p.circuit.ops.count(2)==(n-1).bit_length()
    for start in range(0,len(masks),128):
        batch=masks[start:start+128]
        v=p.circuit.evaluate(pack(batch,n*n),(1<<len(batch))-1)
        for k,y in enumerate(batch):
            reported=read([pair[0] for pair in p.vertices],v,k)
            assert reported == words[start+k] and (not reported or legal(n,y,reported))
    print("Grid dimensions, global side, distinct Hall words, literal boards, entries and NOTs",
          (2*b,4*b),n,len(counts),len(masks),len(p.circuit.ops),p.circuit.ops.count(2),flush=True)


def native():
    n=4
    _,_,edges=grid(2,4)
    plane=planar_cut(n,edges)
    old=square_cut(n,(((0,2),(0,2)),((1,3),(1,3))))
    names=tuple(combinations(range(2*n+2),2))
    even=PermissionHost(2*n+2,n+1)
    pair=[]
    for x in (9238,9246):
        y=65535^x
        file=[*even.clauses,*even.printed_permissions(
            tuple(int(present_cross(i,j,n,y)) for i,j in names))]
        Random(81377).shuffle(file)
        data=NumberedCliqueInput(file)
        received=sum(1 << (n*i+j-n) for (i,j),v in zip(names,data.graph,strict=True)
                     if i<n<=j<2*n and v)
        assert received==y
        pair.append((received,file))
    args=pack([y for y,_ in pair],16)

    def restore(program,host):
        wires=zero_gated_native(program,host)
        v=program.circuit.evaluate(args,3)
        named=[read([pair[0] for pair in program.vertices],v,k) for k in (0,1)]
        return named,[bytearray(v[w] >> k & 1 for w in wires) for k in (0,1)]

    def fails(word,file):
        return sum(not any(word[abs(lit)]==(lit>0) for lit in row) for row in file)

    new,words=restore(plane,even)
    previous,old_words=restore(old,even)
    assert new==[157,0] and previous[0]==255 and not any(words[1])
    assert words[0]==even.lift({i+1 for i in range(8) if 157>>i&1})+bytes(3*len(even.permissions))
    loss=[fails(words[0],file) for _,file in pair]
    old_loss=fails(old_words[0],pair[0][1])
    assert loss==[0,1] and old_loss>0
    odd=PermissionHost(2*n+1,n+1)
    _,odd_words=restore(plane,odd)
    odd_file=[*odd.clauses,*odd.printed_permissions(tuple(
        int(present_cross(i,j,n,pair[0][0])) for i,j in combinations(range(2*n+1),2)))]
    assert not fails(odd_words[0],odd_file)
    assert plane.circuit.ops.count(2)==2
    print("Nonrectangular ladder input, matchings 9238/9246, recovered words, actual square word, "
          "same-print native losses, lengths",new,previous,loss,old_loss,
          (len(pair[0][1]),len(odd_file)),flush=True)


if __name__=="__main__":
    bridge_loops()
    for n,e in ((2,((0,0),(0,1),(1,0))), (3,grid(2,3)[2]), (4,grid(2,4)[2])):
        punctures(n,e)
    all_boards()
    for width in (1,2):
        wall(width)
    native()
