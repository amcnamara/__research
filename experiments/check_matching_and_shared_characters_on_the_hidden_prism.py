"""Rescore three acquired words on identical supported masks of the concealed prism."""

from itertools import product
from random import Random

from check_named_one_seed_horn_certificates import record_named_words
from check_tensor_products_of_small_pauli_line_tests import packed
from inferring_pauli_operators_from_signed_clause_parities import full_literal_parities, verify
from odd_right_labels_for_conditioned_folded_sat_queries import (
    SharedRightCharacters, folded_right_bit, local_word, odd_representation,
)
from public_pauli_labels_on_folded_sat_stars import FoldedStarPrint
from rounding_named_pauli_clause_measurements import ordinary_loss


def measured_scopes(raw,outputs):
    color,nearest = outputs["color"]
    honest,_ = outputs["prism"]
    low = site = None
    for scope,y in nearest.items():
        x = local_word(scope,color)
        if y == x:
            continue
        labels = odd_representation(set(range(8))-{x,x^7},x)
        j = (x^y).bit_length()-1
        if sum(((a^x)>>j)&1 for a in labels)==2:
            low,site = scope,scope[j]
            break
    if low is None:
        raise AssertionError("no received 2/5 disagreement exposed both supported character values")
    high, = (s for s in nearest if site in s and s!=low)
    fillers = []
    used = set(low+high)
    for s,y in nearest.items():
        if not used.intersection(s) and y==local_word(s,color):
            fillers.append(s)
            used.update(s)
        if len(fillers)==3:
            break
    selected = {low,high,*fillers}
    local_rows = {s:[] for s in selected}
    for row in raw:
        s = tuple(sorted(map(abs,row)))
        if s in selected:
            local_rows[s].append(row)
    # Assign the fillers to the next three tagged copies, leaving the designated site in copy one.
    width = max(color)
    offsets = {low:0,high:0,**{s:j*width for j,s in enumerate(fillers,1)}}
    def move(row,k):
        return tuple(v+k if v>0 else v-k for v in row)
    rows = [move(row,offsets[s]) for s in selected for row in local_rows[s]]
    preferred = {v+offsets[s]:color[v] for s in selected for v in s}
    shared = SharedRightCharacters(rows,preferred=preferred)
    assert not shared.patched
    result = []
    for target in (low,high):
        ordered = (target,*fillers)
        tagged = [move(s,offsets[s]) for s in ordered]
        assert tagged == sorted(tagged)
        odd = shared.right_labels(tagged)
        holes = []
        for s in ordered:
            row = min(local_rows[s],key=lambda row:tuple(sorted(row,key=abs)))
            holes.append(sum((lit<0)<<i for i,lit in enumerate(sorted(row,key=abs))))
        def pack(values):
            return sum(x<<(3*i) for i,x in enumerate(values))
        domain = sum(1<<pack(c) for c in product(*(set(range(8))-{h} for h in holes)))
        points = {"color":(pack(nearest[s] for s in ordered),),
                  "odd":odd,"prism":(pack(local_word(s,honest) for s in ordered),)}
        assert all(domain>>y & 1 for yy in points.values() for y in yy)
        result.append((domain,points,target.index(site)))
    assert [len(points["odd"]) for _,points,_ in result]==[3,1]
    return site,result


def physical_comparison(raw,outputs):
    site,models = measured_scopes(raw,outputs)
    printer = FoldedStarPrint(1792)
    direction,axis = packed([1]*896,2), packed([2]*896,2)
    names = {}
    kinds = ("color","odd","prism")
    words = {k:{} for k in kinds}
    rng = Random(5251661)
    for j in range(8):
        pivot = 10**8+j
        indices = rng.sample(range(71),60)
        rows = []
        for side,(domain,points,coordinate) in enumerate(models):
            nearest, = points["color"]
            bit = (nearest>>coordinate)&1
            # Both banks use one designated table, testing this bit, with opposite signs.
            assert bit == ((models[0][1]["color"][0]>>models[0][2])&1)^side
            optional = sum(1<<y for y in range(8**4) if domain>>y&1 and y>>coordinate&1==bit)
            forced = domain^optional
            for i in range(15):
                difference = int(i>=8)
                first_bit = int(4<=i<8)
                noise = (1<<nearest) if difference else 0
                parity = sum(((forced^noise)>>y)&1 for y in points["odd"])%2
                if parity != difference:
                    extra = next(y for y in points["odd"] if y!=nearest and optional>>y&1)
                    noise ^= 1<<extra
                assert not noise & ~optional
                while True:
                    first = rng.getrandbits(8**4)&domain
                    if all(folded_right_bit(points[k],domain,first)==first_bit for k in ("color","odd")):
                        break
                masks = (first,first^forced^noise)
                signed = []
                for mask in masks:
                    address = min(mask,mask^domain)
                    name = names.setdefault((side,address),len(names)+1)
                    signed.append(name if mask==address else -name)
                    for k in kinds:
                        value = folded_right_bit(points[k],domain,address)
                        assert words[k].setdefault(name,value)==value
                index = 2*(15*side+i)
                rows.append((side,*signed,indices[index:index+2],axis,rng.randrange(2)))
        printer.star(pivot,direction,rng.randrange(2),rows)

    assert verify(printer.clauses,full_literal_parities(printer.clauses),1792,printer.operators)
    result = {}
    for k in kinds:
        for flip in (0,1):
            word = {v:b^flip for v,b in words[k].items()}
            for j in range(8):
                counts = []
                for side in (0,1):
                    rows = printer.parents[30*j+15*side:30*j+15*(1+side)]
                    counts.append(sum(not any(word[abs(lit)] ^ (lit<0) for lit in row[1:]) for row in rows))
                word[10**8+j] = int(counts[1]<counts[0])
            full = printer.lift_word(word)
            d = ordinary_loss(printer.clauses,full)
            assert d == (0 if k=="prism" else 32)
            result[k+str(flip)] = record_named_words(printer.clauses,full,525197)
    for fmt in ("bare","decorated"):
        assert len({p[fmt]["signed_clause_sha256"] for p in result.values()})==1
    return site,result
