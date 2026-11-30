"""Independent signed cycles, physical scores, and extremal five-clique comparison costs."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from check_rank_priced_quartet_fits_on_expanding_sat_packets import check_full
from check_selecting_native_sat_words_with_hidden_replication import print_permuted
from one_site_deletion_on_received_signed_sat_pairs import balancing_site, received_site_pair
from ordered_connected_words_from_weighted_signed_cuts import verified_ordered_cut_pair
from rank_priced_quartet_fits_on_received_sat_packets import one_bank_native_words
from replaying_cut_orientations_on_the_numbered_folded_quotient import lift_literal_word
from supported_signed_triangles_in_both_folded_sat_banks import switched_triangle_source


def exact_deletions():
    stats = Counter()
    base = tuple(combinations(range(1,5),2))
    for choices in product(range(4),repeat=len(base)):
        edges = [(a,b if q else -b) for (a,b),opt in zip(base,choices,strict=True)
                 for q in (0,1) if opt>>q & 1]
        got = balancing_site(edges)
        possible = set()
        for bits in product((0,1),repeat=4):
            wrong = [{a,abs(b)} for a,b in edges if (bits[a-1]^bits[abs(b)-1])!=(b>0)]
            if not wrong:
                possible.add(None)
            else:
                possible.update(set.intersection(*wrong))
            stats["independent graph words"] += 1
        if None in possible:
            assert not got.cycle and got.site is None and got.exterior is not None
        elif possible:
            assert possible <= set(got.cycle) and got.site==min(possible)
            stats["unique balancing sites"] += len(possible)==1
            stats["later successful cycle candidates"] += len(got.tested)>1
        else:
            assert got.exterior is None and set(got.tested)==set(got.cycle)
        if got.cycle:
            options = {0}
            for a,b in zip(got.cycle,got.cycle[1:]+got.cycle[:1],strict=True):
                lo,hi=sorted((a,b))
                shifts={int(v>0) for u,v in edges if u==lo and abs(v)==hi}
                options={x^q for x in options for q in shifts}
            assert 1 in options
            stats["observed inconsistent cycles"] += 1
        if got.exterior is not None:
            assert all(got.site in (a,abs(b)) or
                       (got.exterior[a]^got.exterior[abs(b)])==(b>0) for a,b in edges)
    triangles = [(1,2),(2,3),(1,3),(4,5),(5,6),(4,6)]
    assert balancing_site(triangles).exterior is None
    return stats


def change_pivots(rows, seed):
    rng=Random(seed)
    signs=[rng.randrange(2) for _ in range(len(rows)//30)]
    return tuple((-p if signs[i//30] else p,a,b) for i,(p,a,b) in enumerate(rows)),sum(signs)


def literal_triangle(rows, known):
    by_side=[defaultdict(set),defaultdict(set)]
    for p,a,b in rows:
        u,v=sorted(map(abs,(a,b)))
        if u in known and v in known:
            by_side[p<0][u,v].add(1^(a<0)^(b<0))
    for signatures in by_side:
        assert set(signatures)==set(combinations(sorted(known),2))
        assert all(len(vals)==1 for vals in signatures.values())
        assert sum(next(iter(vals)) for vals in signatures.values())%2==1


def old_domain_checks(fixture):
    # A=0, B=C=1 satisfies every independently reversed old clause.
    def old_value(v):
        return (abs(v)-1)%15>=5
    assert all(any(old_value(v)!=(v<0) for v in row) for row in fixture.signed_old)
    assert any(min(row)>0 for row in fixture.signed_old)
    assert any(max(row)<0 for row in fixture.signed_old)
    checked=0
    for a,b in fixture.links:
        ca,cb = ((c%25//5+2*(c%5))%5 for c in (a,b))
        assert ca!=cb
        for side,(c,color) in enumerate(((a,ca),(b,cb))):
            excluded=7 if max(fixture.signed_old[c])<0 else 0
            labels=sorted(set(range(8))-{excluded})
            hole=(labels[0],*(1 if color>>i&1 else 2 for i in range(3)))
            for y in product(labels,range(1,8),range(1,8),range(1,8)):
                left=sum((val&1)<<j for j,val in enumerate(y[1:]))==ca
                if left==side:
                    assert y!=hole
                checked+=1
    # The top designated input evaluates to zero in both canonical left
    # functions. The right domains include every assignment except old 111.
    for j,side in fixture.placements:
        for moving in range(7):
            edge = not (moving & ((1<<(j+1))-1) == (1<<j)-1)
            for frozen in product(range(1,8),repeat=3):
                x=(moving>>j)&1
                left=(x and not (frozen[0]&1)) if side else not x
                assert left!=side or edge
                checked+=1
    return checked


def chart_tradeoff(fixture, rows, mixed_slots):
    """Use the chart certificate only to exhibit the extremizers of the independent bound."""
    bits={}
    for c,slots in fixture.primary_slots:
        color=(c%25//5+2*(c%5))%5
        for j,(a,b,phase) in enumerate(slots):
            opposed=int(color!=0 and (color!=1 or j>=mixed_slots))
            assert a not in bits and b not in bits
            bits[a],bits[b]=0,opposed^phase
    tri=set(fixture.triangle)
    for v in tri:
        bits.setdefault(v,0)
    trap_stars=0
    for i in range(0,len(rows),30):
        star=rows[i:i+30]
        special=[(p,a,b) for p,a,b in star if {abs(a),abs(b)}<=tri]
        if not special:
            continue
        assert len(special)==1
        p0,a,b=special[0]
        status=bits[abs(a)]^bits[abs(b)]^(a<0)^(b<0)
        for p,a,b in star:
            wanted=status^((p<0)!=(p0<0))
            if {abs(a),abs(b)}<=tri:
                continue
            old=bits.setdefault(abs(a),0)
            new=old^wanted^(a<0)^(b<0)
            assert bits.setdefault(abs(b),new)==new
        trap_stars+=1
    pivots={}
    missed=joint=0
    for i in range(0,len(rows),30):
        star=rows[i:i+30]
        banks=[[],[]]
        for p,a,b in star:
            banks[p<0].append(bits[abs(a)]^bits[abs(b)]^(a<0)^(b<0))
        missed+=sum(a==b for a in banks[0] for b in banks[1])
        equal=[arm.count(0) for arm in banks]
        pivots[abs(star[0][0])]=int(equal[0]>equal[1])
        joint+=min(equal)
    primary=len(rows)//30-trap_stars
    assert 10*joint==primary*mixed_slots
    assert missed==primary*(135-3*mixed_slots)
    raws=[{v:bit^f for v,bit in bits.items()} | pivots for f in (0,1)]
    costs=tuple(sum(not any(raw[abs(v)]!=(v<0) for v in row) for row in rows) for raw in raws)
    assert sum(costs)==joint
    return raws,costs,missed


def check_print(f,rows,decorated,switched,stats):
    printed=print_permuted(rows,decorated,7731)
    out=received_site_pair(printed)
    assert set(out.deletion.cycle)==set(f.triangle)
    assert out.deletion.site==min(f.triangle) and len(out.words)==2
    assert {0,1}==set(out.pivots.values())
    assert all(out.words[0][p]==out.words[1][p]==bit for p,bit in out.pivots.items())
    assert all(out.words[0][v]==bit and out.words[1][v]==1-bit
               for v,bit in out.deletion.exterior.items())
    assert all(not one_bank_native_words(printed,negative=side) for side in (False,True))
    check_full(printed,rows,out.words,(0,0),stats)
    stats["constant-bank rejections"]+=2
    observations=(out.deletion.site,sum(out.pivots.values()))
    del out
    if not switched and len(f.signed_old)==25:
        selected=verified_ordered_cut_pair(printed)
        assert selected.method=="full signed banks" and selected.measured_errors==360*len(f.links)
        assert selected.charged_deletion==225*(len(rows)//30)
        check_full(printed,rows,selected.words,selected.costs,stats)
        print("received cut",len(f.links),decorated,selected.costs,flush=True)
        del selected
    identity={abs(v):abs(v) for row in printed for v in row}
    for slots in (0,7,15):
        raws,costs,missed=chart_tradeoff(f,rows,slots)
        words=[lift_literal_word(printed,rows,decorated,identity,raw,cost)[0]
               for raw,cost in zip(raws,costs,strict=True)]
        check_full(printed,rows,words,costs,stats)
        stats["literal tradeoff pairs"]+=1
    return observations


def prescribed_covers(stats):
    for sheets in (3,5):
        f=switched_triangle_source(
            117,sheets=sheets,old_signs=[c%25==0 for c in range(25*sheets)],
            bank_choices=[(h//3)%2 for h in range(12)])
        literal_triangle(f.rows,set(f.triangle))
        found=balancing_site((a,b) for _,a,b in f.rows)
        assert found.site in f.triangle
        adjacency=defaultdict(set)
        raw=found.exterior.copy()
        for i in range(0,len(f.rows),30):
            star=f.rows[i:i+30]
            errors={p<0 for p,a,b in star if (raw[abs(a)] ^ raw[abs(b)]) != (1^(a<0)^(b<0))}
            assert len(errors)<=1
            raw[abs(star[0][0])]=int(False in errors)
            for p,a,b in star:
                for v in (abs(a),abs(b)):
                    adjacency[abs(p)].add(v)
                    adjacency[v].add(abs(p))
        seen, todo=set(),[next(iter(raw))]
        while todo:
            v=todo.pop()
            if v not in seen:
                seen.add(v)
                todo.extend(adjacency[v]-seen)
        assert seen==raw.keys()
        for flip in (0,1):
            bits=raw | {v:b^flip for v,b in found.exterior.items()}
            assert all(any(bits[abs(v)]!=(v<0) for v in row) for row in f.rows)
            stats["prescribed-cover original rows"]+=len(f.rows)
        stats["prescribed connected covers"]+=1


def main():
    stats=exact_deletions()
    print("finite signed graphs",dict(stats),flush=True)
    # The selected seed makes both zero-exterior controls miss their strict cutoff.
    for small,sheets,site,ones in ((True,1,154,(8,7)),(False,1,78,(12,5)),(False,2,8,(8,10))):
        f=switched_triangle_source(117,one_clique=small,sheets=sheets)
        stats["independent primary and triangle truth entries"]+=old_domain_checks(f)
        stats["emitted trap truth entries"]+=f.truth_checks
        for sw in (False,True):
            rows,flips=change_pivots(f.rows,1961) if sw else (f.rows,0)
            literal_triangle(rows,set(f.triangle))
            default=sum(min(sum((p<0)==side and a>0 and b>0 for p,a,b in rows[i:i+30])
                            for side in (False,True)) for i in range(0,len(rows),30))
            if sheets==1:
                assert default==(278 if small else 1836) and 32*default>=3*len(rows)
            for slots in range(16):
                chart_tradeoff(f,rows,slots)
                stats["all-slot primary prices"]+=1
            modes=(False,True) if sheets==1 else (sw,)
            for decorated in modes:
                got=check_print(f,rows,decorated,sw,stats)
                assert got==(site,ones[sw])
            print("independently signed",len(rows)//30,sw,flips,site,ones[sw],default,flush=True)
    prescribed_covers(stats)
    print(dict(stats),flush=True)


if __name__=="__main__":
    main()
