"""Independently score the pair-conflict rule on supported signed SAT banks and both native prints."""

from collections import Counter
from itertools import batched, combinations, product
from random import Random

import networkx as nx

from bank_conflicts_on_received_numbered_sat_stars import (
    audit_numbered_bank_choices, audit_projection, first_orientation, fit_bank_conflicts,
    numbered_bank_pair, signed_banks,
)
from check_direct_native_rows_on_changed_signed_sat_prints import identity, split_one_type
from check_sat_loss_at_five_row_junctions import print_native
from choosing_pivot_polarities_before_exterior_pairs import forest_word, pair_clauses, parity_error
from direct_native_costs_on_pooled_numbered_sat_stars import pair_graph, pool_stars
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word
from retained_folded_cycles_with_incompatible_sat_banks import (
    disjoint_bank_cycles, four_masks, guarded_triangle_banks, left_bit, points, three_bank_trap,
)


def top_faces():
    domains = {m:set(points(m)) for m in product(range(8),repeat=2)}
    cases = 0
    for x,y in product(product(range(3),repeat=2),repeat=2):
        face = {z for z in range(64) if left_bit(z,x,8) and left_bit(z,y,8)}
        parts = {frozenset(v&face) for v in domains.values()}
        assert all(parts)
        for a,b in combinations(parts,2):
            functional = [min(a&b)] if a&b else [min(a),min(b)]
            assert sum(v in a for v in functional)%2 == sum(v in b for v in functional)%2 == 1
            cases += 1
    masks = four_masks()
    face = {z for z in range(64) if left_bit(z,(0,0),8) and left_bit(z,(0,1),8)}
    restricted = []
    for j,m in enumerate((7,0,3,0)):
        d = domains[7,m]
        diff = masks[j]^masks[(j+1)%4]
        rhs = int(j!=3)
        assert all((diff>>z)&1 == (rhs * (z in d)) for z in face)
        if rhs:
            restricted.append(d&face)
    assert len(set(map(frozenset,restricted))) == 3
    assert not set.symmetric_difference(set.symmetric_difference(*restricted[:2]),restricted[2])
    return cases, masks


def old_corner_condition():
    checks = {}
    for a,b in product(range(3),repeat=2):
        face = sum(1 << z for z in range(8) if (z>>a)&(z>>b)&1)
        checked = 0
        for subset in range(1,256):
            if subset.bit_count()>5:
                continue
            domains = [face & ~(1<<s) for s in range(8) if subset>>s&1]
            has_odd_read = any(all((t&d).bit_count()%2 for d in domains)
                               for t in range(256) if not t & ~face)
            obstruction = (face & subset) == face and bool(subset & ~face)
            assert has_odd_read != obstruction
            checked += 1
        checks[a,b] = checked
    # A single axis possibly omitting the global top always admits direct evaluation
    # on every positive-positive row, even if its whole top-face odd system fails.
    special = 0
    for a,b in product(range(3),repeat=2):
        point = next(x for x in range(7) if (x>>a)&(x>>b)&1)
        for missing in range(8):
            domain = 255^(1<<missing)
            masks = [x for x in range(256) if (x & ~domain)==0 and x < (domain^x)]
            for r,s in combinations(masks,2):
                for site in (a,b):
                    values = {(r^s)>>x&1 for x in range(8) if x!=missing and x>>site&1}
                    if len(values)==1:
                        assert (r^s)>>point&1 == next(iter(values))
                        special += 1
    return sum(checks.values()),special


def exact_audits():
    rng = Random(92116)
    trials = counterexamples = certificates = 0
    for n in range(3,8):
        for _ in range(30):
            factors = {}
            for p in range(1,n+1):
                sites = rng.sample(range(1,12),8)
                for j,(a,b) in enumerate(batched(sites,2)):
                    factors[-p,min(a,b),max(a,b)] = (int(j>=2),rng.randrange(2),rng.randrange(1,8))
            sides = signed_banks(factors)
            clauses = pair_clauses(sides)
            vals = []
            for bits in product((0,1),repeat=n):
                if all(any(bits[abs(v)-1] == (v>0) for v in row) for row in clauses):
                    active = [e for j,bit in enumerate(bits,1) for e in sides[j,bit]]
                    vals.append((bits,parity_error(active,forest_word(active))))
            first = first_orientation(range(1,n+1),clauses)
            assert (tuple(first[p] for p in range(1,n+1)) if first else None) == (vals[0][0] if vals else None)
            audit = audit_projection(factors,clauses,n)
            assert audit.complete == all(bad==0 for _,bad in vals)
            if audit.complete:
                certificates += 1
            else:
                word = audit.incompatible_word
                assert dict(vals)[tuple(word[p] for p in range(1,n+1))] > 0
                counterexamples += 1
            trials += 1 << n
    return trials,certificates,counterexamples


def path_projection(clauses):
    """A layer traverses an enabled literal. The final opposite edge tests satisfiability."""
    n = max(abs(v) for c in clauses for v in c)
    banks = [[[],[]] for _ in range(n)]
    next_vertex = len(clauses)+2
    for j,clause in enumerate(clauses):
        for lit in clause:
            a,b = next_vertex,next_vertex+1
            next_vertex += 2
            banks[abs(lit)-1][int(lit>0)].append((a,-b))
            banks.extend(([[(j+1,-a)],[]],[[(b,-j-2)],[]]))
    banks.append([[(1,len(clauses)+1)],[]])
    frames = []
    for p,bank in enumerate(banks):
        for rows in bank:
            assert len(rows) <= 15
            while len(rows)<15:
                rows.append((next_vertex,-next_vertex-1))
                next_vertex += 2
        frames.append((p,tuple(v for rows in bank for edge in rows for v in edge)))
    return ordinary_rows(frames),n


def universal_projection_control():
    clauses = [tuple((1 if corner>>j&1 else -1)*(j+1) for j in range(3)) for corner in range(8)]
    out = []
    for count in (1,4,7,8):
        chosen = clauses[:count]
        raw,n = path_projection(chosen)
        first = raw[0][0]
        factors = pool_stars(((s,1) for s in batched(raw,30)),identity(raw),keep_bank_order=True)
        assert not pair_clauses(signed_banks(factors))
        blocked = 0
        for bits in product((0,1),repeat=n):
            active = [(a,b) for p,a,b in raw
                      if (bits[abs(p)-first] if abs(p)-first<n else 0) == (p<0)]
            fail = parity_error(active, forest_word(active)) > 0
            sat = all(any(bits[abs(v)-1] == (v>0) for v in c) for c in chosen)
            assert fail == sat
            blocked += fail
        out.append((count,len(raw)//30,blocked))
    return out


def structural(cells,constructor):
    packet,raw = constructor(cells)
    factors = pool_stars(((s,1) for s in batched(raw,30)),identity(raw),keep_bank_order=True)
    fit = fit_bank_conflicts(factors)
    graph = nx.Graph()
    for (p,a,b) in factors:
        graph.add_edges_from(((p,a),(p,b)))
    assert nx.is_connected(graph)
    exterior = pair_graph(factors)
    rank = sum(len(block)-1 for block in nx.biconnected_components(exterior) if len(block)>=3)
    audit = audit_projection(factors,fit.clauses,12)
    if constructor == guarded_triangle_banks:
        assert (fit.errors,len(fit.clauses),rank,audit.complete) == (0,cells,29*cells,True)
        assert min(Counter(fit.orientation.values()).values()) >= cells//2
        assert audit.largest == 3
        for b in (0,1):
            assert sum(all((v<0)==bool(b) for v in row) for row in fit.clauses) == cells//2
    elif constructor == disjoint_bank_cycles:
        assert (fit.errors,len(fit.clauses),rank,audit.complete) == (0,2*cells,3*cells,True)
        assert min(Counter(fit.orientation.values()).values()) >= cells
    else:
        assert (fit.errors,len(fit.clauses),rank,audit.complete) == (240*cells,0,30*cells,False)
        assert all(bit==0 for bit in fit.orientation.values())
        sides = signed_banks(factors)
        good = [e for (_,bank),es in sides.items() if bank==1 for e in es]
        assert parity_error(good,forest_word(good)) == 0
    return len(raw)//30,rank,len(fit.clauses),fit.errors,packet.truth_checks


def native(cells,constructor,copies, *, divided=False):
    packet, raw = constructor(cells,copies=copies)
    if divided:
        raw, old, twin = split_one_type(raw)
    results = []
    for decorated in (False,True):
        printed = [r for path in print_native(raw,decorated)[2] for r in path]
        Random(9947).shuffle(printed)
        source, flag = record_from_native(printed)
        assert flag == decorated
        physical = {abs(v):abs(v) for row in printed for v in row}
        stars = {star.pivot: source.rows[30*j:30*j+30] for j,star in enumerate(source.stars)}
        q = next(full_block_quotients(source,(copies,)))[1]
        coords = q.coordinates
        if divided:
            assert coords[old][0] == coords[twin][0] and coords[old][1] != coords[twin][1]
        factors = pool_stars(((s,1) for s in stars.values()),coords,keep_bank_order=True)
        sides = signed_banks(factors)
        bank_scores = []
        for bit in (0,1):
            active = sorted((e for (_,side),es in sides.items() if side==bit for e in es),
                            key=lambda t:(abs(t[0]),abs(t[1]),t[1]<0))
            chart = forest_word(active)
            bits = {v: chart.get(coords[v][0],0)^coords[v][1]
                    for v in {abs(lit) for row in source.rows for lit in row[1:]}}
            pair = [complete_literal_word(printed,source.rows,decorated,physical,stars,
                                          {v:x^s for v,x in bits.items()}) for s in (0,1)]
            bank_scores.append(tuple(score for _,score in pair))
            assert all(set(w)==set(physical) and loss(printed,w)==c for w,c in pair)
        selected = numbered_bank_pair(printed)
        assert all(set(w)==set(physical) and loss(printed,w)==c
                   for w,c in zip(selected.words,selected.costs))
        records = dict(audit_numbered_bank_choices(printed))
        assert records[copies].complete == (constructor != three_bank_trap)
        if constructor == three_bank_trap:
            assert selected.costs == (15*copies*4*cells,)*2 and bank_scores[1] == (0,0)
            assert 16*min(selected.costs) > 45*len(stars)
        else:
            assert selected.costs == (0,0)
            if constructor == guarded_triangle_banks:
                assert all(16*min(pair)>45*len(stars) for pair in bank_scores)
        results.append((len(stars),len(printed),selected.length,selected.costs,bank_scores,
                        tuple((l,a.complete) for l,a in records.items())))
    return results


if __name__ == "__main__":
    print("Joint top faces and the four actual canonical masks",top_faces())
    print("Exact old-corner criterion and single-axis folded atom evaluations",old_corner_condition())
    print("Exhaustive orientation and block-certificate controls",exact_audits())
    print("Empty projections with an incompatible full orientation exactly at satisfiability",
          universal_projection_control())
    for make in (disjoint_bank_cycles,guarded_triangle_banks,three_bank_trap):
        print(make.__name__,[structural(k,make) for k in (2,4,16)])
    print("Two separately forced constants and the passing mixed choice",native(2,guarded_triangle_banks,1))
    print("Independent signed clone on the guarded triangles",native(2,guarded_triangle_banks,4,divided=True))
    print("Failed full reader and the negative-bank control",native(4,three_bank_trap,2))
    print("Minimal overlapping-domain positives",native(4,disjoint_bank_cycles,2))
