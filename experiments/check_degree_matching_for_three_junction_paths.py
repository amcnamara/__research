"""Signed tied-port tensors, exhaustive fixed-role matchings, and full native torus restoration."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import gcd, prod
from random import Random

import networkx as nx

from check_affine_xor_path_evidence import direct_loss
from check_paired_winding_at_native_junctions import integer_h, minimum_word, ratio_floor
from check_three_junction_winding_on_five_external_bits import verify_cone
from degree_matching_for_three_junction_paths import MissingPathCover, select_end_pairs, tied_packet_centers
from paired_winding_at_native_junctions import native_signature, windable, winding_products
from three_junction_winding_on_five_external_bits import ThreeJunctionWinding, pinned_product_rows, scaled_signature
from winding_at_signed_five_row_junctions import BITS, TRIPLES, signed_groups, thermal_table


def packet(scope, shift, far):
    base = (0, 4+shift, 6-2*shift, 9+3*shift)
    return [tuple(-j if bit else j for j, bit in zip(scope, x)) for x in TRIPLES
            for _ in range(39+base[sum(x)] if far else 9*base[sum(x)])]


@cache
def native_profile(dec, g, shift):
    h = integer_h(dec)
    base = (0, 4+shift, 6-2*shift, 9+3*shift)
    values = [prod(h[(x^z).bit_count()]**base[z.bit_count()] for z in range(8))
              for x in (0, 1, 3, 7)]
    divisor = gcd(*values)
    return tuple((x//divisor)**g for x in values)


def literal_menus():
    records = []
    for dec, g in product(BITS, (1, 9)):
        center = native_profile(dec, g, 0)
        equal = native_profile(dec, g, -1)
        one = lambda f: tuple(f[i.bit_count()] for i in range(8))
        def two(f, h):
            return tuple(sum(f[a+b+u]*h[u+c+d] for u in BITS) for a,b,c,d in product(BITS, repeat=4))
        gaps = []
        for w in (one(center), one(equal), two(center,equal), two(equal,equal)):
            gap = max(2*max(p)-sum(p) for p in winding_products(w))
            assert gap > 0
            gaps.append(ratio_floor(gap, sum(w)**2))
        for a, b in ((-1,-1), (1,1), (-2,1), (-2,-2)):
            left, right = native_profile(dec,g,a), native_profile(dec,g,b)
            proper = True
            for u, end in product(BITS, (left, right)):
                pinned = tuple(sum(center[u+c+v]*end[v+d+e] for v in BITS) for c,d,e in TRIPLES)
                proper &= windable(pinned)
            assert proper
            table = tuple(sum(left[x+y+u]*center[u+c+v]*right[v+d+e] for u,v in product(BITS,repeat=2))
                          for x,y,c,d,e in product(BITS,repeat=5))
            for mask, ids in pinned_product_rows():
                p = [table[x]*table[x^mask] for x in ids]
                proper &= 2*max(p) <= sum(p)
            expected = (a,b) != (-2,-2)
            assert proper == expected
            if expected:
                assert verify_cone(tuple(table[x]*table[x^31] for x in range(16))) is not None
            else:
                witness = [table[x]*table[x^13] for x in (18,19,22,23)]
                assert 2*max(witness) > sum(witness)
        records.append((dec,g,gaps))
    return records


def exhaustive_menus():
    # Three centers with private and cyclic shared ends. Test every subset of
    # each center's three legal pairs, including infeasible and Hall cases.
    choices = {i: list(combinations((i, 3+i, 3+(i-1)%3), 2)) for i in range(3)}
    ends = set(range(6))
    good = bad = hall = 0
    for masks in product(range(8), repeat=3):
        menus = {c: [pair for j, pair in enumerate(choices[c]) if masks[c] >> j & 1] for c in choices}
        covers = {tuple(frozenset(pair) for pair in assignment) for assignment in product(*menus.values())
                  if {v for pair in assignment for v in pair} == ends}
        try:
            out = select_end_pairs(ends, menus)
        except MissingPathCover as exc:
            assert not covers
            if 'demands exceed' in str(exc):
                forced = {c: set.intersection(*(set(p) for p in menus[c])) for c in menus}
                used = set.union(*forced.values())
                neighbors = {v for c in exc.centers for p in menus[c] for v in p} - used
                assert neighbors == exc.ends and sum(2-len(forced[c]) for c in exc.centers) > len(neighbors)
                hall += 1
            bad += 1
        else:
            assert tuple(frozenset(out[c]) for c in choices) in covers
            good += 1
    assert hall and good and bad
    return good, bad, hall


def absent_role_cover():
    # After deleting the central cut vertex, three nondivisible lobes remain.
    # A three-scope path using that vertex can meet at most two of them.
    graph = nx.Graph()
    center = ('cut',0)
    for i, lobe in enumerate((nx.complete_bipartite_graph(3,3), nx.circular_ladder_graph(5),
                              nx.circular_ladder_graph(5))):
        a, b = next(iter(lobe.edges))
        lobe.remove_edge(a,b)
        tip = len(lobe)
        lobe.add_edges_from(((a,tip),(tip,b)))
        graph.add_edges_from(((i,u),(i,v)) for u,v in lobe.edges)
        graph.add_edge(center,(i,tip))
    assert len(graph) == 30 and set(dict(graph.degree()).values()) == {3}
    assert nx.is_connected(graph) and sum(nx.triangles(graph).values()) == 0
    graph.remove_node(center)
    sizes = sorted(map(len, nx.connected_components(graph)))
    assert sizes == [7,11,11] and all(n % 3 for n in sizes)
    for dec in BITS:
        h = integer_h(dec)
        assert windable(tuple(h[x.bit_count()]**8 for x in range(8))) and windable((1,)*8)
    return sizes


def repeated_scope_scales():
    h = (F(2,3), F(5,7), F(11,13), F(17,19))
    checked = 0
    for primitive, copies, neutral in product(((0,1,2,0,4,1,0,7), (0,)*8), (1,2,9), (0,1,3)):
        counts = tuple(neutral+copies*k for k in primitive)
        assert native_signature(counts,h) == scaled_signature(counts,h)
        checked += 1
    cold = thermal_table(False)
    counts = tuple(9*(0,3,8,6)[sum(x)] for x in TRIPLES)
    assert native_signature(counts,cold) == scaled_signature(counts,cold)
    return checked+1


def scope_map(edges):
    scopes = {}
    for v, edge in enumerate(edges, 1):
        for role in edge:
            scopes.setdefault(role, []).append(v)
    assert all(len(s) == 3 for s in scopes.values())
    return {role: tuple(sorted(s)) for role, s in scopes.items()}


def torus_scopes(side):
    if side < 6 or side % 2:
        raise ValueError("expected even side at least six")
    edges = set()
    for i,j in product(range(side), repeat=2):
        c,p,s = ((k,i,j) for k in ('C','P','S'))
        for a,b in ((c,p), (c,s), (c,('S',(i-1)%side,j)), (p,('P',i,(j+1)%side)),
                    (s,('S',(i+side//2)%side,j))):
            edges.add(tuple(sorted((a,b))))
    return scope_map(sorted(edges))


def types_for_rows(side, modes):
    labels = {(role,i,j): shift for i,j in product(range(side),repeat=2)
              for role,shift in (('C',0),('P',1),('S',-2))}
    for j, mode in enumerate(modes):
        if mode is None:
            continue
        marks = ((0,0),(3,1)) if mode == 'conflict' else ((0,mode),)
        for i, previous in marks:
            labels['P',i,j] = -2
            labels['S',(i-previous)%side,j] = 1
    return labels


def selected_directions(law, scopes, side):
    reverse = {s:k for k,s in scopes.items()}
    directions = {}
    for path in law.paths:
        center = reverse[path.scopes[1]]
        _,i,j = center
        ends = {reverse[x] for x in (path.scopes[0], path.scopes[2])}
        assert center[0] == 'C' and ('P',i,j) in ends
        flexible, = ends-{('P',i,j)}
        previous = int(flexible != ('S',i,j))
        assert flexible == ('S',(i-previous)%side,j)
        assert directions.setdefault(j, previous) == previous
    return tuple(directions[j] for j in range(side))


def torus_controls(rng):
    side = 6
    scopes = torus_scopes(side)
    centers = {s for k,s in scopes.items() if k[0]=='C'}
    modes = (0, 1, None, 1, 0, None)
    labels = types_for_rows(side, modes)
    rows = [r for k,s in scopes.items() for r in packet(s,labels[k], True)]
    groups = signed_groups(rows)
    assert tied_packet_centers(groups) == centers and all(sum(h.values()) == 351 for h in groups.values())
    assert all(all(abs(sum((2*x[j]-1)*n for x,n in h.items())) == 11 for j in range(3)) for h in groups.values())
    law = ThreeJunctionWinding(rows)
    result = selected_directions(law, scopes, side)
    assert all(m is None or m == x for m,x in zip(modes,result))
    assert len(law.boundary.sites) == 5*side**2//2
    exposures = Counter(v for path in law.paths for v in path.boundary)
    assert set(exposures.values()) == {2} and len(exposures) == 90
    schedule = law.boundary.schedule(F(1,8))[1].bit_length()
    conflict = types_for_rows(side, ('conflict',None,None,None,None,None))
    try:
        ThreeJunctionWinding([r for k,s in scopes.items() for r in packet(s,conflict[k], True)])
    except MissingPathCover:
        pass
    else:
        raise AssertionError("opposed row directions admitted a universal cover")
    # Globally switch and permute a real instance, retaining seven free names.
    # A cover chosen under this evidence may differ from the unpinned one.
    names = sorted({v for s in scopes.values() for v in s})
    switch = {v for v in names if rng.randrange(2)}
    shuffled = [tuple(-v if abs(v) in switch else v for v in rng.sample(r,3)) for r in rng.sample(rows,len(rows))]
    pins = {v:int(v in switch) for v in names[7:]}
    pins[names[8]] ^= 1
    pinned = ThreeJunctionWinding(shuffled, pins=pins)
    full = pinned.sample_exact(rng)
    assert all(full[v] == b for v,b in pins.items()) and direct_loss(shuffled,full) >= 117*side**2
    return result, schedule, len(rows), len(full)


def bipartite_controls(rng):
    scopes = scope_map(product(range(3), range(3,6)))
    profiles = set()
    rt = draws = counted = lifted = 0
    for dec, far in product(BITS,repeat=2):
        centers = {scopes[0], scopes[3]}
        rows = [r for i,s in scopes.items() for r in packet(s,0 if s in centers else -1,far)]
        switch = {1,5,7}
        shuffled = [tuple(-v if abs(v) in switch else v for v in rng.sample(r,3)) for r in rng.sample(rows,len(rows))]
        groups = signed_groups(shuffled)
        assert tied_packet_centers(groups) == centers
        gauge = {v:int(v in switch) for scope in groups for v in scope}
        assert direct_loss(shuffled,gauge) == 234*far
        lifted += minimum_word(shuffled,gauge,dec)
        for h in groups.values():
            slopes = tuple(abs(sum((2*x[j]-1)*v for x,v in h.items())) for j in range(3))
            assert slopes == (11*(1 if far else 9),)*3
            profiles.add((far, sum(h.values()), slopes[0]))
        model = ThreeJunctionWinding(shuffled,dec)
        full = model.sample_exact(rng)
        assert (32*direct_loss(shuffled,full) < 3*len(rows)) == (not far)
        draws += 1
        pins = {v:int(v in switch) for v in (1,2,4,5,7,8,9)}
        pins[4] ^= 1
        model = ThreeJunctionWinding(shuffled,dec,pins=pins,centers=centers)
        hs = thermal_table(dec)
        total = 0
        for a,b in product(BITS,repeat=2):
            word = pins | {3:a, 6:b}
            h = Counter(sum(word[abs(v)] ^ (v<0) for v in row) for row in shuffled)
            total += prod(hs[j]**n for j,n in h.items())
            rt += 1
        total *= 1 << (len(rows)+1)
        assert model.relative_partition(F(1,8),F(1,20),rng) == total
        counted += 1
    feasible = 0
    for cc in combinations(range(6),2):
        ends = set(range(6))-set(cc)
        menus = {c: list(combinations([e for e in ends if set(scopes[c]) & set(scopes[e])],2)) for c in cc}
        try:
            select_end_pairs(ends,menus)
        except MissingPathCover:
            assert (cc[0] < 3) == (cc[1] < 3)
        else:
            feasible += 1
    assert feasible == 9
    return sorted(profiles), feasible, rt, counted, draws, lifted


if __name__ == '__main__':
    rng = Random(4492)
    print("feasible, infeasible and named Hall tests", exhaustive_menus(), flush=True)
    print("lobes preventing any center assignment on the cubic control", absent_role_cover(), flush=True)
    print("direct primitive values and absolute scales for repeated scopes", repeated_scope_scales(), flush=True)
    print("native cone and pin menus, single and adjacent-pair deficit log floors", literal_menus(), flush=True)
    print("K3,3 histograms, role choices, literal weights, exact counts, full draws and lifted rows",
          bipartite_controls(rng), flush=True)
    print("forced row directions, schedule bits, ordinary clauses and full torus names",
          torus_controls(rng), flush=True)
