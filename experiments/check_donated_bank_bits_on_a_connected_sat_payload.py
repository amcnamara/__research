"""Test donated marker choices and a cheaper component parity completion on the same received clauses."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from struct import pack

import networkx as nx

from bank_conflicts_on_received_numbered_sat_stars import numbered_bank_pair
from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from charging_active_cycles_when_choosing_numbered_sat_banks import conditional_numbered_pair
from check_charged_cycles_on_folded_numbered_sat_banks import printed_rows
from choosing_pivot_polarities_before_exterior_pairs import forest_word, odd_literal_word, parity_error
from completing_returned_sat_banks_on_weighted_pair_blocks import numbered_block_completions
from direct_native_costs_on_pooled_numbered_sat_stars import ordered_star_signature
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from matching_projected_tables_on_numbered_sat_squares import matched_numbered_pair
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from reading_signed_sat_multiplicities_with_two_calibrated_banks import occurrence_edges
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


def diagnostic_frames():
    old = [literal_row((1,2,3),hole) for hole in (0,1,2,4,3)]
    frames,_,old_palette,owners = triangle_inventory(old,13,include_owners=True)
    marker = frames[2*owners.index(1)]
    graph = nx.Graph()
    for frame in frames[::2]:
        graph.add_edges_from((abs(a),abs(b)) for a,b in zip(frame[::2],frame[1::2],strict=True))
    triangles = {v for comp in nx.connected_components(graph) if len(comp)==3 for v in comp}
    donation = {}
    for j,(a,b) in enumerate(zip(marker[::2],marker[1::2],strict=True)):
        if abs(a) in triangles:
            donation[int(j>=15)] = (a,b)
    assert set(donation) == {0,1}
    start_name = max(abs(v) for f in frames for v in f)+1
    q = 17
    comparisons = 0
    heavy = []
    for shift,start,ca,cb in product(range(4),(0,3),range(2),range(2)):
        difference = int(shift in (1,2))
        alpha = cb^difference
        sides = [[],[]]
        for bank in (0,1):
            for j in range(start,start+14):
                a = start_name+2*j+(ca^bank)
                b = start_name+2*q+2*((j+shift)%q)+(cb^bank)
                reverse = (-1)**(j%2)
                sides[bank].append((reverse*a,reverse*(b if difference else -b)))
                # The B field is its copy bit XOR the old selector. The A field is zero.
                # Both arms use legal nonconstant differences on the seven moving labels.
                for old_value in (0,1):
                    parity = cb^bank^old_value
                    assert (alpha^bank!=old_value) or parity==difference
                    comparisons += 1
        spare = start_name+4*q+2*len(heavy)
        sides[0].append((spare,spare+1 if alpha else -spare-1))
        for old_value in (0,1):
            assert old_value != alpha or old_value == (1 ^ (sides[0][-1][1]<0))
            comparisons += 1
        sides[1].append(donation[1^alpha])
        frame = tuple(v for side in sides for e in side for v in e)
        assert len(set(map(abs,frame))) == len(frame) == 60
        heavy.extend((frame,tuple(-v for v in frame)))
    assert old_palette>0 and comparisons == 1856
    return frames+heavy


def received_words(printed):
    source,dec = record_from_native(printed)
    rows = source.rows
    stars = {s.pivot:rows[30*i:30*(i+1)] for i,s in enumerate(source.stars)}
    sites = {abs(v) for _,a,b in rows for v in (a,b)}
    graph = nx.Graph()
    graph.add_edges_from((abs(a),abs(b)) for _,a,b in rows)
    large = {v for comp in nx.connected_components(graph) if len(comp)>3 for v in comp}
    payload = [r for r in rows if abs(r[1]) in large]
    affine = odd_literal_word(payload)
    assert affine is not None and odd_literal_word(rows) is None
    counts = Counter(abs(r[0]) for r in payload)
    assert len(large)==68 and set(counts.values())=={28}
    alternatives = {'payload parity':{v:affine.get(v,0) for v in sites}}

    coords = {v:(v,0) for v in sites}
    _,_,old,_,anchors,roles,_,larger = occurrence_edges(stars,coords)
    assert len(larger)==1 and len(anchors)==32
    center = majority_word(old.elements())
    assert all(any(center[abs(v)]==(v>0) for v in row) for row in old)
    z = dict(center)
    z.update({p:center[v]^shift for p,(_,v,shift) in anchors.items()})
    owners = {}
    active = []
    for p,star in sorted(stars.items()):
        banks = ordered_star_signature(star,coords)
        canonical = min(banks,banks[::-1])
        owner = owners.setdefault(canonical,p)
        assert roles[owner] in (1,5)
        side = z[owner] ^ (canonical!=banks)
        active.extend((a,b) for pivot,a,b in star if (pivot<0)==side)
    bits = forest_word(active)
    assert parity_error(active,bits)==0
    alternatives['donated bank'] = {v:bits.get(v,0) for v in sites}
    mapping = {abs(v):abs(v) for row in printed for v in row}
    result = {}
    for name,exterior in alternatives.items():
        result[name] = tuple(complete_literal_word(printed,rows,dec,mapping,stars,
                                                    {v:b^flip for v,b in exterior.items()})
                             for flip in (0,1))
    assert len(counts)==64 and len(stars)==70
    return result


def check():
    q = 43
    residues = {j*j%q for j in range(q)}
    signs = [7 if j in residues else -5 for j in range(q)]
    assert sum(signs)==49
    for k in range(q):
        assert sum(v*signs[(i+k)%q] for i,v in enumerate(signs)) == 19+1584*(k==0)
    assert Fraction(7*sum(-v for v in signs if v<0),sum(map(abs,signs))) == Fraction(105,37) > Fraction(45,16)
    raw = ordinary_rows(tuple(enumerate(diagnostic_frames())))
    for dec in (False,True):
        printed = printed_rows(raw,dec)
        answers = received_words(printed)
        bank = numbered_bank_pair(printed)
        cycle = conditional_numbered_pair(printed)
        fork = matched_numbered_pair(printed,4)
        answers['bank'] = tuple(zip(bank.words,bank.costs,strict=True))
        answers['active cycles'] = tuple(zip(cycle.words,cycle.costs,strict=True))
        answers['signed forks'] = tuple(zip(fork.words,fork.costs,strict=True))
        for exact in (False,True):
            fixed, = numbered_block_completions(printed,exact=exact)
            answers['fixed blocks '+str(exact)] = tuple(zip(fixed.words,fixed.costs,strict=True))
        prices = {}
        for label,pair in answers.items():
            costs = []
            for word,reported in pair:
                actual = sum(not any(word[abs(v)]==(v>0) for v in row) for row in printed)
                assert actual==reported
                costs.append(actual)
            prices[label] = tuple(costs)
        assert prices['donated bank']==(0,0) and prices['payload parity']==(15,15)
        assert prices['bank']==(96,96) and prices['active cycles']==(239,239)
        assert prices['fixed blocks True']==prices['fixed blocks False']==(224,224)
        digest = sha256(b''.join(pack('<iii',*r) for r in printed)).hexdigest()
        print('Original signed clauses',len(printed),digest,prices,flush=True)


if __name__ == '__main__':
    check()
