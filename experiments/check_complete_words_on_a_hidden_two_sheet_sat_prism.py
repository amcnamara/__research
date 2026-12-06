"""Rescore the actual raw words from a two-sheet SAT prism and both native formats."""

import argparse
import base64
from collections import Counter
import hashlib
from itertools import product
import json
from pathlib import Path
from random import Random
from unittest.mock import patch
import zlib

import numpy as np

from check_named_one_seed_horn_certificates import record_signed_word
from check_sat_loss_at_five_row_junctions import print_native
from check_tensor_products_of_small_pauli_line_tests import packed
from check_three_actual_matching_colors_on_hidden_prism_words import work_from_rows
from check_two_sheet_roles_on_a_genuine_unsatisfiable_prism_base import connected_cover, find_modes, proper_five_base
from compact_numbered_raw_rings_for_large_prism_witness_checks import (
    HOLES, hide_raw_array, literal_array_loss, print_ring_array, read_raw_array,
)
from complete_folded_prices_from_three_bipartite_horn_matchings import cheapest_matching_color
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode, literal_row
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from inferring_pauli_operators_from_signed_clause_parities import full_literal_parities, verify
from marked_cographic_syndromes_on_antipodal_horn_regions import priced_nomination_word
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters, folded_right_bit, odd_representation
from one_positive_seed_in_the_signed_sat_ring import read_split, split_work
from public_pauli_labels_on_folded_sat_stars import FoldedStarPrint
from reading_variable_consistency_rings_from_signed_sat_clauses import read_ring
import reading_union_labels_on_punctured_folded_sat_scopes as binary_policy
from recovering_the_old_formula_from_signed_prism_conflicts import prism_center_word
from rounding_named_pauli_clause_measurements import ordinary_loss
from ternary_edge_factors_from_signed_sat_clauses import signed_tables
from two_point_clause_roles_on_the_received_signed_sat_prism import two_point_prism_center
from truncated_common_characters_on_two_hole_sat_scopes import numbered_truncated_common_word, truncated_labels


def compare_array_reader():
    old = proper_five_base()
    rows = print_ring_array(old)
    assert Counter(map(tuple,rows.tolist()))==Counter(encode(old).rows)
    count = 0
    for seed in (549,550,551):
        raw = hide_raw_array(rows.copy(),seed)
        ring = read_raw_array(raw)
        reference = read_ring(Counter(map(tuple,raw.tolist())))
        assert tuple(map(tuple,ring.old))==reference.old
        for j in range(512):
            parent = np.array([0]+[j>>k&1 for k in range(9)],dtype=np.uint8)
            word,_ = ring.extend(parent)
            expected,_ = reference.extend(dict(enumerate(parent)),allow_failed=True)
            assert all(word[v]==b for v,b in expected.items())
            assert literal_array_loss(raw,word)==literal_array_loss(ring.old,parent)
            count += 1
    return len(rows),count


def archive_bits(word):
    sites = len(word)-1
    bits = np.packbits(word[1:],bitorder="little").tobytes()
    encoded = base64.b64encode(zlib.compress(bits,9)).decode("ascii")
    check = np.unpackbits(np.frombuffer(zlib.decompress(base64.b64decode(encoded)),dtype="u1"),bitorder="little")
    assert np.array_equal(check[:sites],word[1:]) and not np.any(check[sites:])
    return encoded


def raw_words():
    base = proper_five_base()
    source = connected_cover(base,find_modes(base),1,77317)
    solvers = (("typed",two_point_prism_center),("previous",prism_center_word),("color",cheapest_matching_color))
    ring,words,failed,report,observed = measure_raw_prism_words(source,solvers,5251771)
    assert report["clauses"]==9_930_000 and report["sites"]==5_958_000
    assert [len(failed[k]) for k,_ in solvers]==[0,2,min(observed["color"]["costs"])]
    assert len(failed["color"])>0
    return ring,words,failed,report


def measure_raw_prism_words(source,solvers,seed):
    """Give each solver the same numbered raw clauses, then rescore every returned site."""
    _,work = work_from_rows(source)
    raw = hide_raw_array(print_ring_array(split_work(work)),seed)
    del work
    assert len(raw)==331_000*len(source)
    digest = hashlib.sha256(raw.astype("<i4",copy=False).data).hexdigest()
    ring = read_raw_array(raw)
    work,owners,_ = read_split(tuple(map(tuple,ring.old.tolist())))
    tables = signed_tables(work)
    reports,words,failed,inspections = {},{},{},{}
    for name,solver in solvers:
        observed = {}
        assignment,lost,_ = priced_nomination_word(tables,work,lambda p:solver(p,observed))
        parent = np.zeros(int(np.abs(ring.old).max())+1,dtype=np.uint8)
        for v,g in owners.items():
            parent[v] = assignment[g]
        word,misses = ring.extend(parent)
        assert len(word)-1==198_600*len(source) and lost==len(misses)==literal_array_loss(raw,word)
        reports[name] = {"unsatisfied":lost,"packed_little_endian_zlib_base64":archive_bits(word)}
        words[name],failed[name] = word,misses
        inspections[name] = observed
        print("Raw source-only return",name,lost,observed.get("costs"),flush=True)
    return ring,words,failed,{"clauses":len(raw),"sites":len(words["typed"])-1,
                              "sha256_signed_little_endian_i32_rows":digest,"words":reports},inspections


def raw_corner(s,word):
    return sum(int(word[v])<<j for j,v in enumerate(s))


def target_models(ring,words,failed,name):
    for row_id in failed[name]:
        low = ring.z[row_id]
        site = int(low[0])
        ids = int(ring.low[site]),int(ring.high[site])
        value = raw_corner(low,words[name])
        common = set(range(8))-set(HOLES[ring.masks[ids[0]]])
        assert value not in common
        odd = odd_representation(common,value)
        if sum((v^value)&1 for v in odd)==2:
            break
    else:
        raise AssertionError("no repaired least-named nominee with two moving odd labels")
    used = set(map(int,ring.scopes[ids[0]]))|set(map(int,ring.scopes[ids[1]]))
    fillers = []
    for j,(s,h) in enumerate(zip(ring.scopes,ring.masks,strict=True)):
        if not used.intersection(s) and all(raw_corner(s,w) not in HOLES[h] for w in words.values()):
            fillers.append(j)
            used.update(map(int,s))
        if len(fillers)==3:
            break
    width = len(words[name])-1
    selected = (*ids,*fillers)
    offset = {j:(0 if i<2 else (i-1)*width) for i,j in enumerate(selected)}
    tagged = {j:tuple(int(v)+offset[j] for v in ring.scopes[j]) for j in selected}
    old_rows = [literal_row(tagged[j],h) for j in selected for h in HOLES[ring.masks[j]]]
    shared = {}
    for kind,w in words.items():
        preferred = {v:int(w[v-offset[j]]) for j in selected for v in tagged[j]}
        shared[kind] = SharedRightCharacters(old_rows,preferred)
        assert not shared[kind].patched
    def pack_values(values):
        return sum(v<<(3*i) for i,v in enumerate(values))
    result = []
    for j in ids:
        order = [j,*fillers]
        scopes = [tagged[i] for i in order]
        points = {}
        for kind,w in words.items():
            near = []
            for i in order:
                v = raw_corner(ring.scopes[i],w)
                if v in HOLES[ring.masks[i]]:
                    assert len(HOLES[ring.masks[i]])==2
                    v ^= 1
                near.append(v)
            points[kind] = (pack_values(near),)
            if kind!="typed":
                points[kind+"_odd"] = shared[kind].right_labels(scopes)
                points[kind+"_truncated"] = truncated_labels(shared[kind],scopes)
        holes = [min(HOLES[ring.masks[i]]) for i in order]
        domain = sum(1<<pack_values(c) for c in product(*(set(range(8))-{h} for h in holes)))
        assert all(domain>>v&1 for p in points.values() for v in p)
        result.append((domain,points,tagged[j].index(site)))
    assert [len(p[name+"_odd"]) for _,p,_ in result]==[3,1]
    return site,result


def native_packet(all_models):
    printer = FoldedStarPrint(1792)
    direction,axis = packed([1]*896,2),packed([2]*896,2)
    names,words = {},{}
    rng = Random(5251774)
    for packet,(target,models) in enumerate(all_models.items()):
        for j in range(8):
            pivot = 10**8+8*packet+j
            indices = rng.sample(range(71),60)
            rows = []
            for side,(domain,points,coordinate) in enumerate(models):
                nearest, = points[target]
                bit = nearest>>coordinate&1
                assert bit==(models[0][1][target][0]>>models[0][2]&1)^side
                optional = sum(1<<v for v in range(8**4) if domain>>v&1 and v>>coordinate&1==bit)
                forced = domain^optional
                for i in range(15):
                    first_bit = int(i>=7)
                    noise = 0
                    if sum(forced>>v&1 for v in points[target+"_odd"])%2:
                        v = next(v for v in points[target+"_odd"] if v!=nearest and optional>>v&1)
                        noise = 1<<v
                    while True:
                        first = rng.getrandbits(8**4)&domain
                        if all(folded_right_bit(points[k],domain,first)==first_bit for k in (target,target+"_odd")):
                            break
                    signed = []
                    for mask in (first,first^forced^noise):
                        address = min(mask,mask^domain)
                        z = names.setdefault((packet,side,address),len(names)+1)
                        signed.append(z if mask==address else -z)
                        for k,p in points.items():
                            value = folded_right_bit(p,domain,address)
                            assert words.setdefault(k,{}).setdefault(z,value)==value
                    pos = 2*(15*side+i)
                    rows.append((side,*signed,indices[pos:pos+2],axis,rng.randrange(2)))
            printer.star(pivot,direction,rng.randrange(2),rows)
    assert verify(printer.clauses,full_literal_parities(printer.clauses),1792,printer.operators)
    ordinary = {}
    for kind,w in words.items():
        for flip in (0,1):
            bits = {v:b^flip for v,b in w.items()}
            for j in range(8*len(all_models)):
                counts = [sum(not any(bits[abs(lit)]^(lit<0) for lit in r[1:])
                              for r in printer.parents[30*j+15*side:30*j+15*(side+1)]) for side in (0,1)]
                bits[10**8+j] = int(counts[1]<counts[0])
            full = printer.lift_word(bits)
            lost = ordinary_loss(printer.clauses,full)
            if kind=="typed":
                assert lost==0
            elif not kind.endswith("_truncated"):
                assert lost>=56
            ordinary[kind+str(flip)] = full,lost
    pivots = [abs(printer.clauses[i][0]) for i in range(0,len(printer.clauses),30)]
    exteriors = sorted({abs(v) for row in printer.clauses for v in row[1:]})
    number = {v:i+1 for i,v in enumerate(exteriors+pivots)}
    clauses = tuple(tuple(number[lit] if lit>0 else -number[-lit] for lit in row) for row in printer.clauses)
    results = {k:{} for k in (*ordinary,"public_portfolio")}
    for decorated,fmt in ((False,"bare"),(True,"decorated")):
        _,_,blocks = print_native(clauses,decorated)
        rng = Random(5251776+decorated)
        printed = [tuple(rng.sample(r,3)) for block in blocks for r in block]
        rng.shuffle(printed)
        for k,(source,lost) in ordinary.items():
            renamed = {number[v]:bit for v,bit in source.items()}
            full = lift_named_word(clauses,renamed,decorated)
            results[k][fmt] = record_signed_word(printed,full,lost)
        with patch.object(binary_policy,"named_two_sat",wraps=binary_policy.named_two_sat) as binary:
            full,lost = numbered_truncated_common_word(printed,4)
        assert binary.call_count==1 and lost==0
        results["public_portfolio"][fmt] = record_signed_word(printed,full,lost)
    for fmt in ("bare","decorated"):
        assert len({r[fmt]["signed_clause_sha256"] for r in results.values()})==1
    return results


def replay():
    ring,words,failed,raw = raw_words()
    models = {k:target_models(ring,words,failed,k) for k in ("previous","color")}
    native = native_packet({k:r for k,(_,r) in models.items()})
    print("Both native prices",{k:[f["unsatisfied"] for f in r.values()] for k,r in native.items()},flush=True)
    return {"raw":raw,"sites":{k:site for k,(site,_) in models.items()},"native":native}


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--words",action="store_true")
    parser.add_argument("--write-words",action="store_true")
    args = parser.parse_args()
    print("Independent signed-array ring comparisons",compare_array_reader(),flush=True)
    if args.words or args.write_words:
        archive = json.dumps(replay(),indent=2)+"\n"
        path = Path(__file__).with_name("complete_received_two_sheet_prism_words.json")
        if args.write_words:
            path.write_text(archive)
        else:
            assert path.read_text()==archive
