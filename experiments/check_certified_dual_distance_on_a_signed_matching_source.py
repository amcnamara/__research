"""Verify pathwidth, pivot certificates, high-order independence, signed observations and physical means."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from affine_physical_xor_path import AffineSystem, from_affine_clauses
from certified_dual_distance_on_a_signed_matching_source import ParityCell, SharedMatchingSource
from constructing_consistent_matchings import gf2_rank
from check_physical_gate_graph import body_fixture
from check_physical_gibbs_comparisons_on_signed_matching_sources import K4, marked_family, signed_formula, words
from equality_of_recoded_physical_measurement_replies import recoded_predicates
from mask_only_estimates_for_sparse_physical_checks import digit_intervals
from physical_gibbs_categories_in_the_endpoint_names import binary_endpoint_probes, fixed_category_cuts, read_endpoint_word
from physical_gibbs_comparisons_on_signed_matching_sources import checksum, exact_one_rows, guarded_three_contact_source
from three_gibbs_levels_on_adjacent_sat_restrictions import ACCURACY


def literal_score(rows, word, width):
    raw = word.to_bytes((width+7)//8,'little')
    def true(v):
        j = abs(v)-1
        return ((raw[j//8] >> (j%8)) & 1) == (v > 0)
    return sum(not any(true(v) for v in row) for row in rows)


def cells():
    controls = 0
    for rhs in (0,1):
        cell = ParityCell((1,2,3),(4,5,6),rhs)
        rows = tuple(row for scope in cell.scopes() for row in exact_one_rows(scope))
        for outside in range(8):
            accepted = [inside for inside in range(8) if not literal_score(rows,outside | (inside << 3),6)]
            assert len(accepted) == int(outside.bit_count()%2 == rhs)
            if accepted:
                bits = [0,*(int(outside >> i & 1) for i in range(3)),0,0,0]
                cell.complete(bits)
                assert sum(v << j for j,v in enumerate(bits[4:])) == accepted[0]
            controls += 8
    return controls


def geometry(source):
    first, last, occurrences = {}, {}, Counter()
    maximum = 0
    for j,bag in enumerate(source.path_bags()):
        maximum = max(maximum,len(bag))
        for v in bag:
            assert v not in last or last[v] == j-1
            first.setdefault(v,j)
            last[v] = j
    adjacency = {}
    count_scopes = 0
    for scope in source.scopes():
        names = tuple(map(abs,scope))
        assert max(first[v] for v in names) <= min(last[v] for v in names)
        occurrences.update(names)
        for v in names:
            adjacency.setdefault(v,set()).update(names)
        count_scopes += 1
    seen = {1}
    queue = [1]
    while queue:
        for v in adjacency[queue.pop()]-seen:
            seen.add(v)
            queue.append(v)
    span = 9*source.copies-4 if source.stages == 1 else 18*source.copies-13
    cells_per_group = 2*source.copies-1 if source.stages == 1 else 4*source.copies-3
    assert len(seen) == len(first) == source.width == source.groups*span-9
    assert set(occurrences.values()) == {2} and maximum <= (15 if source.stages == 1 else 24)
    assert count_scopes == len(source.split_scopes) + 3*(source.groups*cells_per_group-2)
    return maximum-1, count_scopes


def certificate(source, exhaustive, rng):
    rows = source.observation_rows()
    rank = len(rows)
    system = AffineSystem(source.blocks*source.copies,
                          [(x,(source.target >> j)&1) for j,x in enumerate(rows)],{})
    assert rank == system.rank == source.groups-source.old.variables
    certified = system.distance_from_bases(source.basis_certificate())
    assert certified == source.copies*source.stages
    if source.stages == 2:
        assert sum(row.bit_count() for row in rows) == system.mask.bit_count()
    assert all(x.bit_count() == 2*source.copies for x in rows)
    combinations_to_check = range(1,1 << rank) if exhaustive else [rng.randrange(1,1 << rank) for _ in range(128)]
    checked = 0
    for dual in combinations_to_check:
        combined = projected = 0
        for j,((a,b),row) in enumerate(zip(source.check_blocks,rows,strict=True)):
            if dual >> j & 1:
                combined ^= row
                projected ^= (1 << a) | (1 << b)
        assert projected.bit_count() >= 2 and projected.bit_count()%2 == 0
        assert combined.bit_count() == source.copies*projected.bit_count()
        if source.stages == 2:
            assert combined.bit_count() == 2*source.copies*dual.bit_count()
        checked += 1
    return rank, certified, checked


def small_law():
    rng = Random(867040)
    source = SharedMatchingSource(signed_formula(((1,2,3),(1,4,5)),(0,0),rng),5,4)
    assert certificate(source,True,rng) == (1,4,1)
    bags, scopes = geometry(source)
    a,b = source.pairs[0]
    counts = Counter()
    printed = tuple(source.clauses())
    for picks, shares in product(product(range(3),repeat=2), product(range(8),repeat=2)):
        parts = [0]*6
        parts[a],parts[b] = shares
        w = source.complete(picks,parts)
        assert not literal_score(printed,w,source.width)
        observed = sum(((w >> (v-1)) & 1) << j for j,v in enumerate((*source.share_names(a),*source.share_names(b))))
        assert source.evidence(w) == observed.bit_count()%2
        counts[observed] += 1
    total = sum(counts.values())
    probs = [F(sum(c for x,c in counts.items() if x.bit_count()%2 == i),total) for i in (0,1)]
    assert probs == [F(5,9),F(4,9)]
    tested = 0
    for size in range(4):
        for sites in combinations(range(8),size):
            mask = sum(1 << j for j in sites)
            marginal = Counter()
            for x,c in counts.items():
                marginal[x & mask] += c
            assert len(marginal) == 1 << size and set(marginal.values()) == {total >> size}
            tested += 1
    tetrahedron = SharedMatchingSource(signed_formula(K4,(2,7,4,0),rng),6,5)
    return (total,tested,probs,bags,scopes), certificate(tetrahedron,True,rng)


def extend_xors(width, word, masks):
    """Complete the auxiliary variables of the actual proper affine-clause printer."""
    fresh = width+4
    for mask in masks:
        running = 0
        while mask:
            bit = mask & -mask
            running ^= int(bool(word & bit))
            word |= running << (fresh-1)
            fresh += 1
            mask ^= bit
    return fresh-1, word


def predicate_lift(source, constrained, raw, query, positive, nested):
    outer_masks = [row << source.groups for row in source.observation_rows()]
    width, for_evidence = extend_xors(source.width,raw,outer_masks)
    assert not literal_score(constrained,for_evidence,width)
    measured = checksum(raw,source.width,query,(1,),0)
    site = width+1
    bits = for_evidence | (measured << (site-1))
    mask = (query[0] % (1 << source.width)) | (1 << (site-1))
    largest,bits = extend_xors(site,bits,[mask])
    # Three pinned zeros followed by two one-hot residue states.
    bits |= (1 << (largest+3)) | (1 << (largest+6+measured))
    scores = tuple(literal_score(rows,bits,largest+9) for rows in nested)
    assert (scores[0] == 0, scores[1] == 0) == (True, measured == 0)
    assert positive == (measured == 0)
    return sum(map(len,nested))


def guarded_controls(disjoint_checks):
    rng = Random(112901)
    eight = tuple(tuple(-v if x >> (v-1) & 1 else v for v in (1,2,3)) for x in range(8))
    family, body = marked_family(2)
    observations, exact, numerical, predicate_rows = [], [], [], 0
    common = None
    for instance,original in enumerate((eight[:-1]+eight[:1], eight)):
        parent = guarded_three_contact_source(original,3)
        source = SharedMatchingSource(parent.clauses,parent.width,3,disjoint_checks=disjoint_checks)
        printed = tuple(source.clauses())
        if common is None:
            common = printed, source.observation_rows(), source.target
        else:
            assert (printed,source.observation_rows()) == common[:2] and source.target != common[2]
        rank,_,_ = certificate(source,False,rng)
        width, scopes = geometry(source)
        legal = [parent.lift()]
        for w in words(original,3):
            choices = [tuple(j for j,v in enumerate(c) if ((w >> (abs(v)-1)) & 1) == (v>0)) for c in original]
            legal.extend(parent.lift(w,selections=p) for p in product(*choices))
        assert len(set(legal)) == len(legal)
        queries = source.dense_queries(parent)
        assert all(40*source.stages*(q[0] % (1 << source.width)).bit_count() >= source.width for q in queries)
        representatives = {}
        for old in legal:
            raw = source.lift(old,[rng.getrandbits(2) for _ in range(source.blocks)])
            assert source.decode(raw) == old and source.evidence(raw) == source.target
            assert not literal_score(printed,raw,source.width)
            for query in queries:
                trit = checksum(raw,source.width,query,(1,),0)
                representatives.setdefault((query,trit),raw)
        categories = [min(j for q,j in representatives if q==query) for query in queries]
        assert categories == ([1,0] if instance == 0 else [1,1])
        for _ in range(4):
            assert not literal_score(printed, source.draw_base(rng), source.width)
        conditional = F(len(legal),3**len(source.split_scopes))
        scaled = conditional*(1 << rank)
        assert scaled <= 2*F(2**39,3**25)**len(original)
        exact.append((len(legal),scaled))
        observations.append((rank,source.width,len(printed),width))
        constrained = source.observed_formula()
        for which,(q,j) in enumerate(zip(queries,categories,strict=True)):
            nested = recoded_predicates(constrained,source.width,q,(1,),0)
            predicate_rows += predicate_lift(source,constrained,representatives[q,j],q,j==0,nested)
            for decorated in (False,True):
                payload = instance | (which << 1)
                native = family.native((instance,which,int(j==2),int(j>0)),decorated)
                probes = binary_endpoint_probes(family,decorated)
                assert read_endpoint_word(native.row,probes[:2]) == payload
                assert read_endpoint_word(native.row,probes[2:]).bit_count() == j
                midpoint = sum(digit_intervals(native.rows,len(native.invert),sum(native.invert))[j],F(0))/2
                cuts = fixed_category_cuts(native,body+1,body)
                assert sum(midpoint >= cut for cut in cuts) == j
                optimum = F(body*(0,97,128)[j],128*8)
                low = (4*len(native.invert)+2*optimum)/native.rows
                high = low+(2*(body+1+4*optimum/3)/369+F(body+1,1 << 65))/native.rows
                assert max(abs(low-midpoint),abs(high-midpoint)) <= ACCURACY
                numerical.append((native.rows,j))
    return observations, exact, predicate_rows, numerical


def growing_bank(disjoint_checks):
    parent = guarded_three_contact_source(((1,2,3),),3)
    source = SharedMatchingSource(parent.clauses,parent.width,20 if disjoint_checks else 40,
                                  disjoint_checks=disjoint_checks)
    rank,distance,_ = certificate(source,False,Random(321))
    assert (rank,distance) == (36,40)
    product_budget = F((1 << rank)-1, 1 << distance)
    scaled_mass = F(13*(1 << rank),3**len(source.split_scopes))
    assert product_budget < F(1,16) and scaled_mass < F(3,8)
    return rank,distance,2*source.copies,geometry(source),scaled_mass


def disjoint_bank_marginals():
    source = SharedMatchingSource(signed_formula(((1,2,3),(1,4,5),(1,6,7)),(0,0,0),Random(75831)),
                                  7,3,disjoint_checks=True)
    assert certificate(source,True,Random(16)) == (2,6,3)
    geometry(source)
    blocks = tuple(i for pair in source.check_blocks for i in pair)
    banks = source.basis_certificate()
    masks = [a | b for a,b in combinations(banks,2)]
    joint = Counter()
    marginals = 0
    for picks in product(range(3),repeat=3):
        projected = []
        for parts in product(range(4),repeat=len(blocks)):
            tape = [0]*source.blocks
            for block,part in zip(blocks,parts,strict=True):
                tape[block] = part
            w = source.complete(picks,tape)
            joint[source.evidence(w)] += 1
            projected.append(w >> source.groups)
        for mask in masks:
            counts = Counter(w & mask for w in projected)
            assert len(counts) == 16 and set(counts.values()) == {16}
            marginals += 1
    law = tuple(F(joint[j],joint.total()) for j in range(4))
    assert law == (F(1,3),F(2,9),F(2,9),F(2,9))
    return joint.total(), marginals, law


def actual_path():
    edges = [(j,j+1) for j in range(8) for _ in range(24)]
    rows, _, parents = body_fixture(9,edges,None,1,1,670232)
    full = [(parents[j],parents[j+1]) for j in range(8)]
    target = from_affine_clauses(rows,2,17,{},[(full,0)],{},0)
    assert target.system.distance_from_bases([1 << i for i in range(8)]) == 8
    body,stage = target.local.body,target.local.stage
    bits = {abs(v): 0 for row in rows for v in row}
    colors = [0]*(3*len(rows))
    tau = tuple(bits[v] for v in body.selector_ids)
    parent_bits = tuple(bits[v] for v in body.parent_ids)
    for group in stage.edge_groups:
        for g in group:
            ids = body.work_ids[g]
            local = stage.parent_group(g,parent_bits)
            for gates in product((0,1),repeat=len(ids)-1):
                c0,c1 = (local.controls(tau,(y,*gates)) for y in (0,1))
                if c0 != c1:
                    break
            else:
                raise AssertionError("no gate setting exposes this path output")
            bits.update(zip(ids[1:],gates,strict=True))
            for j,slot in stage.base.positions[g]:
                if c0[slot] != c1[slot]:
                    colors[3*j:3*j+2] = (c1[slot],1)
    entries = target.output_entries(range(8),bits,colors)
    means = [prod(1-2*p for _,p in entries[i]) for i in range(8)]
    assert all(len(entries[i])==24 and 0 < abs(means[i]) <= target.eta for i in range(8))
    bias = prod(means)
    even = sum(prod((1+(-1)**((w >> i)&1)*m)/2 for i,m in enumerate(means))
               for w in range(256) if w.bit_count()%2==0)
    assert 2*even-1 == bias and 0 < bias <= target.eta**8
    return len(rows), sum(map(len,entries.values())), bias.denominator.bit_length()-bias.numerator.bit_length()


def raw_mask_control():
    rng = Random(298751)
    clauses = signed_formula(((1,2,3),(1,4,5)),(0,0),rng)
    source = SharedMatchingSource(clauses,5,2,disjoint_checks=True)
    old = sorted(words(clauses,5))
    models = {source.lift(w,parts) for w in old for parts in product((0,1),repeat=source.blocks)}
    assert len(models) == len(old) << source.blocks
    anchor = min(models)
    raw_rank = gf2_rank([w ^ anchor for w in models])
    assert raw_rank >= source.blocks
    hits = 0
    for d in (1,2,5):
        for _ in range(32):
            rows = tuple(rng.getrandbits(source.width+1) for _ in range(d))
            signs,offset = tuple(rng.choice((1,2)) for _ in range(d)),rng.randrange(3)
            floor = min((offset+sum(sign for j,sign in enumerate(signs) if y >> j & 1))%3 for y in range(1 << d))
            hits += any(checksum(w,source.width,rows,signs,offset)==floor for w in models)
    return len(old), len(models), raw_rank, hits


if __name__ == '__main__':
    print("literal parity-cell assignments and low-order raw marginals", cells(), small_law())
    print("actual 24-copy path rows, conditional output odds, parity-bias bit scale", actual_path())
    print("disjoint row samples, pairs of whole banks conditional on every split, syndrome law", disjoint_bank_marginals())
    print("consistent old words, complete lifts, affine dimension, full-mask minimum hits out of 96", raw_mask_control())
    for disjoint in (False,True):
        print("disjoint, certified banks, exact ambient distance, primal width and scaled evidence",
              disjoint,growing_bank(disjoint))
        print("guarded original-word mass, signed predicate rows and both full printers", guarded_controls(disjoint))
