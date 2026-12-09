"""Verify both active certificate types, the splice, and their original numbered consequences."""

from itertools import combinations, permutations, product
from math import isqrt
from random import Random

from check_literal_gate_extraction_on_the_numbered_half_clique_host import check_native_proof
from check_named_hall_cliques_on_positive_cross_permissions import catalogue, has_perfect, read
from check_shared_negations_on_matching_products import pack
from coloring_certificates_on_numbered_half_clique_clauses import ColorArm, proof_for_color_plan
from forced_changes_of_named_bipartite_matching_witnesses import facet_chain, mask_of
from joint_matching_and_hall_witnesses_on_positive_permissions import diagonal_coface, joint_certificates, sliced_joint
from naming_hall_cliques_on_positive_cross_permissions import native_wires
from shared_inversions_for_maximum_cardinality_matching import change_levels
from width_three_consequences_of_numbered_clique_panels import NumberedCliqueInput, public_host


def witness_menus(n):
    full = (1 << (n*n))-1
    permutations_ = [mask_of(order) for order in permutations(range(n))]
    rectangles = catalogue(n)
    output = []
    for y in range(full+1):
        pm = [word for word in permutations_ if word & y == 0]
        clique = [word for edges, word in rectangles if edges & ~y == 0]
        assert bool(pm) != bool(clique)
        output.append((pm,clique))
    return output


def small():
    result = []
    for n in range(1,5):
        menus = witness_menus(n)
        for free, falling in ((False,False),(True,False),(True,True)):
            p = joint_certificates(n,free_padding=free,falling_tag=falling)
            c = p.circuit
            assert len(c.inversions) == c.ops.count(2) == (n*n-int(free and not falling)).bit_length()
            for start in range(0,len(menus),512):
                graphs = list(range(start,min(start+512,len(menus))))
                v = c.evaluate(pack(graphs,n*n),(1 << len(graphs))-1)
                for i,g in enumerate(graphs):
                    ms,hs = menus[g]
                    tag = v[p.tag]>>i&1
                    m = read(p.matching,v,i)
                    h = read([w[0] for w in p.vertices],v,i)
                    assert tag == (bool(hs) ^ falling)
                    if hs:
                        assert h in hs and m == ((1 << (n*n))-1 if free else 0)
                        assert read([w[1] for w in p.vertices],v,i) == ((1 << (2*n))-1)^h
                    else:
                        assert m in ms and h == 0
            result.append((n,free,falling,len(menus),len(c.ops),len(c.inversions)))
    return result


def power_of_two():
    n = 8
    full = (1 << (n*n))-1
    diagonal = mask_of(tuple(range(n)))
    rng = Random(3068)
    graphs = [0, full, full^diagonal, diagonal]
    graphs.extend((full^diagonal) | (1 << (n*i+i)) for i in range(n))
    for weight in (1, 8, 31, 32, 33, 56, 63):
        graphs.append(sum(1 << e for e in rng.sample(range(n*n), weight)))
    p = joint_certificates(n,free_padding=True)
    c = p.circuit
    assert len(c.inversions) == c.ops.count(2) == 6
    v = c.evaluate(pack(graphs,n*n),(1 << len(graphs))-1)
    for i,y in enumerate(graphs):
        pm = has_perfect(n, full^y)
        assert v[p.tag]>>i&1 == int(not pm)
        m = read(p.matching,v,i)
        h = read([w[0] for w in p.vertices],v,i)
        if pm:
            assert m.bit_count()==n and not (m&y) and has_perfect(n,m) and h==0
        else:
            assert m==full and h.bit_count()==n+1
            assert read([w[1] for w in p.vertices],v,i) == ((1 << (2*n))-1)^h
            assert all(y>>(n*a+b)&1 for a in range(n) if h>>a&1
                       for b in range(n) if h>>(n+b)&1)
    return len(graphs),len(c.ops),len(c.inversions)


def exact_two():
    menus = witness_menus(2)
    options = [ms or [h << 4 for h in hs] for ms,hs in menus]
    optimum = [16,16]
    tried = 0
    for choices in product(*options):
        tried += 1
        for free in (False,True):
            # Rising tag and the extremal inactive blocks allow every crossing to be free.
            words = [w if w<16 else w|256|(15 if free else 0) for w in choices]
            optimum[free] = min(optimum[free],change_levels(words)[-1])
    assert optimum == [4,3]
    return tried,optimum


def cofaces():
    costs = []
    for n in (1,2,3,4,8):
        for free in (False,True):
            c,tag,matching,stars = diagonal_coface(n,free_padding=free)
            graphs = list(range(1<<n))
            v = c.evaluate(pack(graphs,n),(1<<len(graphs))-1)
            for i,u in enumerate(graphs):
                assert (v[tag]>>i&1) == bool(u)
                m=read(matching,v,i)
                h=read(stars,v,i)
                assert m == (mask_of(tuple(range(n))) if free or not u else 0)
                assert h == (((1<<n)-1)|((u&-u)<<n) if u else 0)
            assert len(c.inversions) == (n-int(free)).bit_length()
            costs.append((n,free,len(c.inversions)))
    return costs


def completed_splice(n):
    p = joint_certificates(n)
    c = p.circuit
    full = (1 << (n*n))-1
    cache = {}
    def report(y):
        if y not in cache:
            v = c.evaluate([(y>>e)&1 for e in range(n*n)],1)
            cache[y] = (v[p.tag],read(p.matching,v,0),read([w[0] for w in p.vertices],v,0),
                        tuple(v[w] for w in c.inversions))
        return cache[y]
    def selector(side,x):
        tag,m,_,_ = report(full^x)
        assert tag == 0
        return tuple(next(j for j in range(side) if m >> (i*side+j)&1) for i in range(side))
    prefix = facet_chain(n,selector)
    lasts = [full^x for x,_ in prefix]
    permutation_ = mask_of(prefix[-1][1])
    # Keep unused terminal tree edges until the whole length-D prefix is realized.
    if lasts[-1] != full^permutation_:
        lasts.append(full^permutation_)
    y = full
    reverse = [y]
    for _ in range(n-1):
        tag,_,h,_ = report(y)
        assert tag and h.bit_count()==n+1
        used = [n*i+j for i,j in enumerate(prefix[-1][1]) if h>>i&1 and h>>(n+j)&1]
        assert used and all(y>>e&1 for e in used)
        y ^= 1 << used[0]
        reverse.append(y)
    path = lasts + reverse[::-1]
    raw = [report(y) for y in path]
    assert all(not a&~b and a!=b for a,b in zip(path,path[1:]))
    assert all(s[3]>=t[3] for s,t in zip(raw,raw[1:]))
    declines = sum(bool(m1 & ~m2 or h1 & ~h2) for (_,m1,h1,_),(_,m2,h2,_) in zip(raw,raw[1:]))
    assert declines==(n-1)**2+n and raw[0][0]==0 and raw[-1][0]==1
    switches = sum(s[3]!=t[3] for s,t in zip(raw,raw[1:]))
    assert switches >= declines
    return len(c.ops),len(c.inversions),len(prefix)-1,declines,switches,len(path)


def native():
    n=3
    source=public_host(8)
    p=joint_certificates(n)
    base=len(p.circuit.ops)
    raw_wires=native_wires(p,source)
    perm_mask=273
    missing_path=sum(1<<e for e in (0,3,4,7,8))
    ordinary=511^missing_path
    flips=[ordinary | (1<<e) for e in (0,4,8)]
    graphs=[ordinary,*flips]
    v=p.circuit.evaluate(pack(graphs,9),(1<<len(graphs))-1)
    outputs=[]
    for pos,y in enumerate(graphs):
        graph=tuple(int(i<6 and j<6 and (i//3==j//3 or y>>(3*i+j-3)&1)) for i,j in combinations(range(8),2))
        permissions=list(source.printed_permissions(graph))
        if v[p.tag]>>pos&1:
            h=read([w[0] for w in p.vertices],v,pos)
            physical=bytearray((v[w]>>pos)&1 for w in raw_wires)
            choose={i+1 for i in range(6) if h>>i&1}
            assert physical==source.lift(choose)+bytearray(3*len(graph))
            assert all(any(physical[abs(l)]==(l>0) for l in row)
                       for block in (source.clauses,permissions) for row in block)
            outputs.append((y,h,len(physical)-1,len(source.clauses)+len(permissions)))
        else:
            m=read(p.matching,v,pos)
            assert m==perm_mask
            colors=tuple(range(n))+tuple(next(i for i in range(n) if m>>(i*n+j)&1)
                                         for j in range(n))+(0,0)
            assert all(colors[i]!=colors[j] for (i,j),e in zip(combinations(range(8),2),graph) if e)
            data=NumberedCliqueInput([*source.clauses,*permissions])
            certificate=proof_for_color_plan(data,(ColorArm(0,colors,frozenset()),))
            assert not certificate.proof.steps[certificate.root].clause
            stats=check_native_proof(data,certificate.proof,(certificate.root,),certificate.definitions,
                                     certificate.truth,lambda lit:lit)
            assert stats[0]==len(certificate.proof.steps)
            outputs.append((y,m,*stats))
    return base,len(p.circuit.ops),len(p.circuit.inversions),outputs


def power_two_native():
    source = public_host(6)
    p = sliced_joint(2)
    raw = native_wires(p,source)
    graphs = [6,7,14]
    v = p.circuit.evaluate(pack(graphs,4),7)
    assert len(p.circuit.inversions) == 2 and v[p.tag] == 6
    assert read(p.matching,v,0) == 9
    sizes = []
    for i in (1,2):
        y = graphs[i]
        h = read([w[0] for w in p.vertices],v,i)
        chosen = {j+1 for j in range(4) if h>>j&1}
        physical = bytearray(v[w]>>i&1 for w in raw)
        edges = [int(a<4 and b<4 and (a//2==b//2 or y>>(2*a+b-2)&1))
                 for a,b in combinations(range(6),2)]
        printed = list(source.printed_permissions(edges))
        assert physical == source.lift(chosen)+bytearray(3*len(edges))
        assert all(any(physical[abs(l)]==(l>0) for l in row)
                   for block in (source.clauses,printed) for row in block)
        sizes.append((y,h,len(physical)-1,len(source.clauses)+len(printed)))
    return len(p.circuit.ops),len(p.circuit.inversions),sizes


def side_prices():
    strict=0
    for j in range(1,513):
        threshold=1<<(2*j+1)
        a=isqrt(threshold)
        if 4*threshold >= (2*a+1)**2:
            continue
        n=a+1
        assert (n*n-n).bit_length() == (n*n-n+1).bit_length() == (n*n).bit_length() == 2*j+2
        strict+=1
    return strict


if __name__=='__main__':
    print('two-shore gate arrays',small(),flush=True)
    print('power-of-two free-padding array',power_of_two(),flush=True)
    print('all side-two legal tables, canonical and optional decreases',exact_two(),flush=True)
    print('canonical and optional fixed permutation cofaces',cofaces(),flush=True)
    print('side twelve actual splice and growing strict indices',completed_splice(12),side_prices(),flush=True)
    print('opposite native signs from the same array',native(),flush=True)
    print('power-of-two free-padding native array',power_two_native(),flush=True)
