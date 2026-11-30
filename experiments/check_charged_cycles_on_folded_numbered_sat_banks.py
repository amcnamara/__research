"""Price shared bank guards and verify the conditional choices on two complete native encodings."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial
from random import Random

from bank_conflicts_on_received_numbered_sat_stars import (
    fit_bank_conflicts, numbered_bank_pair, pooled_trials, signed_banks,
)
from charging_active_cycles_when_choosing_numbered_sat_banks import (
    charged_blocks, conditional_numbered_pair, fit_cycle_charges,
)
from completing_returned_sat_banks_on_weighted_pair_blocks import numbered_block_completions, physical_bank_word
from check_opposite_pivot_words_on_balanced_pooled_stars import raw_checks
from check_sat_loss_at_five_row_junctions import print_native
from choosing_pivot_polarities_before_exterior_pairs import forest_word
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word
from retained_folded_cycles_with_incompatible_sat_banks import three_bank_trap


def factors_from(rows):
    return {(-p,min(a,b),max(a,b)):(bank,1^difference,w) for p,bank,a,b,difference,w in rows}


def direct_price(rows, pins):
    sites = sorted({v for p,bank,a,b,d,w in rows for v in (a,b)})
    result = None
    for bits in product((0,1),repeat=len(sites)-1):
        word = dict(zip(sites,(0,*bits)))
        cost = sum(w for p,bank,a,b,d,w in rows if pins[p] == bank and word[a]^word[b] != d)
        result = cost if result is None else min(result,cost)
    return result


def local_controls():
    same = [(1,0,1,2,1,7),(2,0,2,3,0,7),(1,0,3,4,0,7),(2,0,1,4,0,7)]
    impossible = [*same[:2],(1,1,3,4,0,7),same[3]]
    multiple = [(1,0,1,2,1,1),(2,0,1,2,1,1),(3,0,2,3,0,1),(4,0,1,3,0,1)]
    parallel = [(1,0,1,2,0,5),(2,1,1,2,1,7),(3,0,1,2,1,2)]
    dense = [*multiple,(5,0,3,4,1,3),(6,1,2,4,1,4),(7,0,1,4,1,2)]
    lengths = []
    for rows in (same,impossible,multiple,parallel,dense):
        factors = factors_from(rows)
        blocks = charged_blocks(factors,8)
        selectors = sorted({r[0] for r in rows})
        full = {bits: direct_price(rows,dict(zip(selectors,bits)))
                for bits in product((0,1),repeat=len(selectors))}
        for partial in product((None,0,1),repeat=len(selectors)):
            pins = {p:b for p,b in zip(selectors,partial) if b is not None}
            compatible = [v for bits,v in full.items()
                          if all(j is None or i==j for i,j in zip(bits,partial))]
            mean = F(sum(compatible),len(compatible))
            assert mean == sum(block.conditional(pins) for block in blocks)
        fit = fit_cycle_charges(factors,8)
        assert fit.errors == direct_price(rows,fit.orientation) and fit.errors <= fit.expected
        lengths.append((len(full),fit.expected,fit.errors,fit.block_counts))
    assert [v[1] for v in lengths[:3]] == [F(7,4),0,F(3,16)]
    assert charged_blocks(factors_from(multiple),2) is None
    # Beyond the table cap, a single long cycle still has an exact analytic charge.
    long = [(j+1,0,j+1,(j+1)%40+1,int(j==0),j+3) for j in range(40)]
    fit = fit_cycle_charges(factors_from(long),2)
    assert (fit.expected,fit.errors,fit.block_counts) == (F(3,2**40),0,(0,1,0))
    return lengths


def exceptional_packet(copies=2):
    """All eight bank triples each force their own signed contradiction."""
    banks = [[[],[]] for _ in range(3)]
    for j,bits in enumerate(product((0,1),repeat=3)):
        vertices = [3*j+i+1 for i in range(3)]
        for p,bank in enumerate(bits):
            a,b = vertices[p], vertices[(p+1)%3]
            # Opposed signed literals require differences 0,0,1 around a triangle.
            banks[p][bank].append((a,-b if p<2 else b))
    fresh = 25
    frames = []
    for pair in banks:
        frame = []
        for bank in pair:
            while len(bank)<15:
                bank.append((fresh,-(fresh+1)))
                fresh += 2
            frame.extend(v for edge in bank for v in edge)
        for sign in (1,-1):
            frames.extend([tuple(sign*v for v in frame)]*copies)
    return ordinary_rows(tuple(enumerate(frames)))


def mixed_trap(cells,heavy,copies):
    packet, original = three_bank_trap(cells,heavy=heavy,copies=copies)
    rows = []
    start = 0
    for j,(_,mass) in enumerate(packet.frames):
        end = start + 2*mass*copies*30
        flip = j<3*cells and j//3%2==1
        rows.extend((-p if flip else p,a,b) for p,a,b in original[start:end])
        start = end
    assert start == len(original)
    return rows


def printed_rows(raw, decorated):
    printed = [row for bundle in print_native(raw,decorated)[2] for row in bundle]
    Random(9947).shuffle(printed)
    return tuple(printed)


def constant_forest(printed, source, decorated, coords, factors, value):
    banks = signed_banks(factors)
    active = sorted((edge for (_,b),edges in banks.items() if b==value for edge in edges),
                    key=lambda edge:(abs(edge[0]),abs(edge[1]),edge[1]<0))
    forest = forest_word(active)
    sites = {abs(v) for row in source.rows for v in row[1:]}
    bits = {v:forest.get(coords[v][0],0)^coords[v][1] for v in sites}
    physical = {abs(v):abs(v) for row in printed for v in row}
    stars = {s.pivot:source.rows[30*j:30*j+30] for j,s in enumerate(source.stars)}
    result = [complete_literal_word(printed,source.rows,decorated,physical,stars,
                                    {v:b^flip for v,b in bits.items()}) for flip in (0,1)]
    words, costs = zip(*result)
    raw_checks(printed,words,costs)
    return costs


def native_cases():
    cases = (("published",three_bank_trap(4,heavy=4,copies=2)[1]),
             ("mixed",mixed_trap(2,32,1)),("all eight forbidden",exceptional_packet()))
    results = {}
    for name,rows in cases:
        reports = []
        for decorated in (False,True):
            printed = printed_rows(rows,decorated)
            new = conditional_numbered_pair(printed)
            raw_checks(printed,new.words,new.costs)
            fixed = conditional_numbered_pair(printed,keep_banks=True)
            raw_checks(printed,fixed.words,fixed.costs)
            old = numbered_bank_pair(printed)
            raw_checks(printed,old.words,old.costs)
            source,_ = record_from_native(printed)
            stars = {s.pivot:source.rows[30*j:30*j+30] for j,s in enumerate(source.stars)}
            length,coords,factors = next(pooled_trials(source,stars))
            old_fit = fit_bank_conflicts(factors)
            assert old_fit is not None
            constant = [constant_forest(printed,source,decorated,coords,factors,b) for b in (0,1)]
            fit = new.fit
            assert fit is not None and new.length == length
            assert fixed.length == length and fixed.costs == new.costs and fixed.fit.orientation == fit.orientation
            pivots = physical_bank_word(stars,coords,fit.orientation)
            assert all(all(word[p] == b for p,b in pivots.items()) for word in fixed.words)
            heavy = next(numbered_block_completions(printed,lengths=(length,)))
            raw_checks(printed,heavy.words,heavy.costs)
            assert heavy.orientation == old_fit.orientation
            assert heavy.pivots == physical_bank_word(stars,coords,old_fit.orientation)
            assert all(all(word[p] == b for p,b in heavy.pivots.items()) for word in heavy.words)
            changed = sum(fit.orientation[p] != old_fit.orientation[p] for p in fit.orientation)
            if name == "published":
                assert new.costs==(0,0) and old.costs==(480,480) and constant==[(480,480),(0,0)]
                assert (fit.expected,fit.errors,changed)==(30,0,4)
                assert heavy.costs == (120,120)
            elif name=="mixed":
                assert new.costs==(0,0) and old.costs==(480,480) and constant==[(480,480)]*2
                assert (fit.expected,fit.errors,changed,heavy.costs)==(F(15,2),0,1,(15,15))
            else:
                assert fit.expected == fit.errors == 4 and sum(new.costs)<=4
            reports.append((len(printed),len(stars),new.length,fit.expected,fit.errors,
                            changed,new.costs,old.costs,heavy.costs,constant))
        results[name] = reports
    return results


def full_inventory_prices():
    # The ideal atoms carry hidden copy indices even though the receiver sees numeric type names.
    for copies in (60,61,75,173):
        injections = factorial(copies)//factorial(copies-60)
        assert copies*factorial(60) <= 60*injections
    for u in range(2,35):
        assert (60*5**u).bit_length()+30-29*7**u <= -1380
    e = F(1,2**25)
    c = 6*e
    removed = 61*c+2*e
    q = F(61,59)*16*e+3*e
    mean = F(15,4)*(1-q)-15*removed
    assert mean > F(3749,1000)
    rate = 2*(mean-F(13,4))**2/225 - F(1,2**1380)
    assert rate > F(2,1000)
    socket = F(1,120)-60*F(694,1000)/3571320-F(501,10**14)
    assert socket > F(83,10000)
    coherent_changes = (F(13,4)-F(45,16))/15-removed
    physical_changes = (3-F(4,2**48)-F(45,16))/15-removed
    assert coherent_changes > F(291,10000) and physical_changes > F(124,10000)
    return tuple(map(float,(mean,rate,socket,coherent_changes,physical_changes)))


def folded_atom_control():
    # One genuine proper clause, one row per bank, four distinct injected indices.
    # Choose the no-optional-flip event at a supported positive noise level in each row.
    # Its probability is constant in the uniformly chosen first right table.
    full = (1<<7)-1
    forced = sum(1<<j for j in range(7) if j%2)
    masks = []
    for difference in (forced,full^forced):
        bank = []
        for g in range(1<<7):
            h = g^difference
            a,b = min(g,full^g),min(h,full^h)
            # Move two of the 256 equal weight units onto g=0, one each from g=1,2.
            mass = 4 if g == 0 else (1 if g in (1,2) else 2)
            bank.append((a,b,int((g!=a)^(h!=b)),mass))
        masks.append(bank)
    counts = Counter()
    perturbed = Counter()
    for x,y in product(*masks):
        a,b,q,first_mass = x
        c,d,r,second_mass = y
        for i,j,k,l in permutations(range(4)):
            first = (*sorted((4*a+i,4*b+j)),q)
            second = (*sorted((4*c+k,4*d+l)),r)
            counts[first,second] += 1
            perturbed[first,second] += first_mass*second_mass
    largest = F(max(counts.values()), counts.total())
    assert largest == F(1,24576) and counts.total() == 393216
    assert largest <= F(1,2**12) and perturbed.total() == 4*counts.total()
    clipped = sum(min(4*mass,perturbed[s]) for s,mass in counts.items())
    excess = 1-F(clipped,perturbed.total())
    assert 0 < excess <= 2*F(2,256)
    descending = sorted(perturbed.values(),reverse=True)
    maximum = F(descending[0],perturbed.total())
    assert maximum > largest
    for r in (1,17,256,len(counts)//2,len(counts)):
        assert F(sum(descending[:r]),perturbed.total()) <= r*largest+excess
    return len(counts),largest,maximum,excess


if __name__ == "__main__":
    print("Repeated guards, guarded bundles, full small tables and long cycle:",local_controls(),flush=True)
    print("Full-inventory fixed-bank mean and both certified rates:",full_inventory_prices(),flush=True)
    print("Folded two-row signed signature atom and all indexed pairs:",folded_atom_control(),flush=True)
    for name,result in native_cases().items():
        print(name,result)
