"""Enumerate literal coefficients, opposing original outputs and full signed branches."""

from collections import Counter
from itertools import combinations, permutations
from random import Random

from check_bracketing_matching_and_hall_words_on_positive_permissions import present_cross
from check_joint_certificates_on_fixed_bipartite_hosts import check_words
from check_literal_gate_extraction_on_the_numbered_half_clique_host import check_native_proof
from check_named_hall_cliques_on_positive_cross_permissions import catalogue, read
from check_named_hall_cuts_with_one_unmatched_pair import full_matchings, legal
from check_shared_negations_on_matching_products import pack
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from coloring_certificates_on_numbered_half_clique_clauses import ColorArm, proof_for_color_plan
from joint_words_on_an_installed_augmenting_path_host import (
    arc_cell, dense_arcs, joint_words, ordered_arcs, path_host, read_both,
)
from naming_hall_cliques_on_positive_cross_permissions import native_wires
from width_three_consequences_of_numbered_clique_panels import NumberedCliqueInput, public_host


def scatter(mask, cells):
    return sum(1 << e for k,e in enumerate(cells) if mask>>k&1)


def full_coefficients(values):
    """All subset coefficients from literal zero/one truth values at missing arc masks."""
    a = values.copy()
    step = 1
    while step < len(a):
        for start in range(step, len(a), 2*step):
            for i in range(start,start+step):
                a[i] -= a[i-step]
        step *= 2
    return a


def graph_census(n):
    arcs = dense_arcs(n)
    m = len(arcs)
    index = {arc:k for k,arc in enumerate(arcs)}
    cells = [arc_cell(n,u,v) for u,v in arcs]
    full, fixed = path_host(n,arcs)
    rects = catalogue(n)
    orders = full_matchings(n)
    paths = []
    for size in range(n):
        for internal in permutations(range(1,n),size):
            trace = (0,*internal,n)
            paths.append(sum(1 << index[edge] for edge in zip(trace,trace[1:])))
    raw = []
    yes = []
    counts = Counter()
    longest = 0
    for z in range(1<<m):
        x = fixed|scatter(z,cells)
        y = full^x
        queries = []
        def permission(e):
            queries.append(e)
            return y>>e&1
        h,w = read_both(n,arcs,permission)
        unordered = {tuple(sorted((e//n,e%n+1))) for e in queries}
        assert len(unordered) == len(queries)
        assert (legal(n,y,w) if h else w in orders and not w&y)
        has = int(any(not p&~x for p in orders))
        assert has == int(any(not path&~z for path in paths)) == int(not h)
        yes.append(has)
        raw.append(y)
        longest = max(longest,len(queries))
    reach = full_coefficients(yes)
    hall = full_coefficients([1-v for v in reversed(yes)])
    for z,w in enumerate(reach):
        selected = [edge for i,edge in enumerate(arcs) if z>>i&1]
        vertices = {v for e in selected for v in e}
        union = 0
        for path in paths:
            if not path&~z:
                union |= path
        # A topological order exists iff the arcs in z increase in some order.
        dag = any(all(order[u]<order[v] for u,v in selected) for order in vertex_orders(n))
        exact = ((-1)**(len(selected)-len(vertices)+1)
                 if selected and union==z and dag else 0)
        assert w == exact
        counts['nonzero']+=int(bool(w))
        counts['cyclic path union']+=int(bool(z) and union==z and not dag)
        counts['arc outside all paths']+=int(union!=z)
    tri = sum(1<<index[e] for e in ordered_arcs(n))
    actual_reach=reach[tri]
    # Specialize the other arcs to absent: their positive permissions are ONE.
    forward = ordered_arcs(n)
    bits = [index[e] for e in forward]
    restricted=[yes[scatter(x,bits)] for x in range(1<<len(bits))]
    actual_hall=full_coefficients([1-b for b in reversed(restricted)])[-1]
    assert actual_reach == (-1)**(len(forward)-n) and actual_hall == (-1)**(n+1)
    assert max(mask.bit_count() for mask,coeff in enumerate(reach) if coeff) == len(forward)
    assert max(mask.bit_count() for mask,coeff in enumerate(hall) if coeff) == len(forward)
    assert longest == len(forward)
    print('Dense installed face: side, graphs, nonzero coefficients, cyclic/irrelevant controls, '
          'ordered reach/Hall coefficients, full dense coefficient and worst actual reads',
          n,len(raw),dict(counts),actual_reach,actual_hall,reach[-1],longest,flush=True)
    if n <= 3:
        # Bracket permission increase: a missing matching at ylo and a Hall rectangle
        # at yhi must meet at a changing optional cell, allowing all true reports.
        checks = 0
        menus = {y:([p for p in orders if not p&y],
                    [r for r,_ in rects if not r&~y]) for y in raw}
        for a in raw:
            for b in raw:
                if a&~b:
                    continue
                for p in menus[a][0]:
                    for r in menus[b][1]:
                        hit=p&r
                        assert hit and not hit&~(a^b) and not hit&fixed
                        checks+=1
        print('All comparable opposing original reports in the dense installed face',n,checks,flush=True)


def vertex_orders(n):
    for internal in permutations(range(1,n)):
        yield (0,*internal,n)


def calibration(n):
    f=ordered_arcs(n)
    _,fixed=path_host(n,f)
    orders=full_matchings(n)
    cells=[arc_cell(n,u,v) for u,v in f]
    truth=[int(any(not p&~(fixed|scatter(z,cells)) for p in orders)) for z in range(1<<len(f))]
    # Use a direct alternating sum, independent of the full dense Möbius transform.
    a=sum(v*(-1)**(len(f)-z.bit_count()) for z,v in enumerate(truth))
    b=sum((1-v)*(-1)**z.bit_count() for z,v in enumerate(truth))
    assert a==(-1)**(len(f)-n) and b==(-1)**(n+1)
    print('Independent permutation coefficient at ordered side',n,len(f),a,b,flush=True)


def gate_controls(n, arcs, exhaustive):
    host,fixed=path_host(n,arcs)
    cells=tuple(arc_cell(n,u,v) for u,v in sorted(arcs))
    m=len(cells)
    full=(1<<(n*n))-1
    if exhaustive:
        masks=[(full^host)|scatter(y,cells) for y in range(1<<m)]
    else:
        rng=Random(136+n+m)
        masks=[(full^host)|scatter(y,cells) for y in
               [0,(1<<m)-1,*(rng.getrandbits(m) for _ in range(24))]]
        # Explicitly protect an augmenting path or a nonempty source cut.
        for _ in range(12):
            reached={0,*[i for i in range(1,n) if rng.getrandbits(1)]}
            cut=sum(1<<arc_cell(n,u,v) for u,v in arcs if u in reached and v not in reached)
            background=(full^host)|scatter(rng.getrandbits(m),cells)
            masks.extend((background|cut,background&~(1<<arc_cell(n,0,n))))
    records=[]
    for free,fall in ((False,False),(True,False),(True,True)):
        built=joint_words(n,arcs,free_padding=free,falling_tag=fall)
        assert built.optional==cells
        assert built.support & ~fixed == host & ~fixed
        p=built.program
        expected=(m-int(free and not fall)).bit_length()
        assert len(p.circuit.inversions)==p.circuit.ops.count(2)==expected
        labels=Counter()
        for start in range(0,len(masks),256):
            results=check_words(n,p,cells,masks[start:start+256],falling_tag=fall,
                                zero_padding=(not free or fall))
            labels.update(tag for tag,_ in results)
        records.append((free,fall,len(p.circuit.ops),expected,dict(labels)))
    print('Literal endpoints on installed host, side, optional arcs, checked masks, '
          'convention/free and falling, entries, NOTs, signs',n,m,len(masks),records,flush=True)


def original_branches():
    # Two length-two augmenting paths, with four genuinely optional ports.
    n=3
    arcs=((0,1),(0,2),(1,3),(2,3))
    _,fixed=path_host(n,arcs)
    optional=tuple(arc_cell(n,u,v) for u,v in arcs)
    full=511
    changed=arc_cell(n,2,3)
    negative=full^(fixed|(1<<arc_cell(n,0,2))|(1<<changed))
    positive=negative|(1<<changed)
    assert (negative,positive)==(117,373)
    host=public_host(8)
    vertices=list(combinations(range(8),2))

    def numbered(y):
        graph=tuple(int(present_cross(i,j,n,y)) for i,j in vertices)
        rows=[*host.clauses,*host.printed_permissions(graph)]
        # Only the numbered rows enter the received-graph parser.
        Random(61377).shuffle(rows)
        rows[0]=tuple(reversed(rows[0]))
        return rows,NumberedCliqueInput(rows)

    def recovered_y(data):
        return sum(1<<(n*i+j-n) for (i,j),v in zip(vertices,data.graph,strict=True)
                   if i<n<=j<2*n and v)

    low_rows,low_file=numbered(negative)
    high_rows,high_file=numbered(positive)
    low,high=(recovered_y(data) for data in (low_file,high_file))
    assert (low,high)==(negative,positive)
    odd=PermissionHost(7,4)
    odd_graph=tuple(int(present_cross(i,j,n,high)) for i,j in combinations(range(7),2))
    odd_rows=[*odd.clauses,*odd.printed_permissions(odd_graph)]
    reports=[]
    matching=None
    for free in (False,True):
        p=joint_words(n,arcs,free_padding=free).program
        before=len(p.circuit.ops)
        even_wires=native_wires(p,host)
        even_entries=len(p.circuit.ops)
        odd_program=joint_words(n,arcs,free_padding=free).program
        odd_wires=native_wires(odd_program,odd)
        coords=[((low>>e)&1)|(((high>>e)&1)<<1) for e in optional]
        values=p.circuit.evaluate(coords,3)
        odd_values=odd_program.circuit.evaluate(coords,3)
        assert values[p.tag]==2
        m=read(p.matching,values,0)
        h=read([v[0] for v in p.vertices],values,1)
        assert m==266 and legal(3,high,h)
        assert read(p.matching,values,1)==(511 if free else 0)
        assert len(p.circuit.inversions)==(2 if free else 3)
        fields=bytearray(values[w]>>1&1 for w in even_wires)
        odd_fields=bytearray(odd_values[w]>>1&1 for w in odd_wires)
        picked={i+1 for i in range(6) if h>>i&1}
        assert fields==host.lift(picked)+bytes(3*len(host.permissions))
        assert odd_fields==odd.lift(picked)+bytes(3*len(odd.permissions))
        def failures(raw,rows):
            return sum(not any(raw[abs(l)]==(l>0) for l in row) for row in rows)
        assert failures(fields,high_rows)==failures(odd_fields,odd_rows)==0
        assert failures(fields,low_rows)==1
        reports.append((free,len(p.circuit.inversions),before,even_entries,len(odd_program.circuit.ops),
                        m,h,len(high_rows),len(odd_rows),len(fields)-1,len(odd_fields)-1))
        matching=m
    colors=tuple(range(n))+tuple(next(i for i in range(n) if matching>>(n*i+j)&1)
                                 for j in range(n))+(0,0)
    assert all(colors[i]!=colors[j] for (i,j),v in zip(vertices,low_file.graph,strict=True) if v)
    arm=proof_for_color_plan(low_file,(ColorArm(0,colors,frozenset()),))
    assert not arm.proof.steps[arm.root].clause
    receipt=check_native_proof(low_file,arm.proof,(arm.root,),arm.definitions,arm.truth,lambda v:v)
    assert receipt[0]==len(arm.proof.steps)
    print('Diamonds, raw masks, named outputs, original positive words, '
          'negative refutation (lines/axioms/ternaries)',(low,high),reports,receipt,flush=True)


if __name__ == '__main__':
    for side in range(1,5):
        graph_census(side)
    for side in range(2,6):
        calibration(side)
    diamond=((0,1),(0,2),(1,3),(2,3))
    gate_controls(3,diamond,True)
    gate_controls(4,ordered_arcs(4),True)
    gate_controls(4,dense_arcs(4),True)
    for side in (8,12):
        gate_controls(side,ordered_arcs(side),False)
        gate_controls(side,dense_arcs(side),False)
    original_branches()
