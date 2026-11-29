"""Products of sixty exterior slots, graph immersions, and scored physical completions."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from high_girth_near_parity_gap import girth
from high_girth_tables_for_balanced_pivot_sources import (
    distinct_star_colors, find_palette, lift_table, optimal_word, ordinary_rows, powered_slots, rectangle_error,
    product_price, round_product, sample_table, smooth_sections, star_loss, tagged_graph, tree_ball, trim_table,
)


def cloud_controls(rng):
    stars=[(1,-2,3,4),(-3,2,-4,1),(1,3,2,-4),(2,-1,-4,3)]
    counts=Counter()
    rules=[]
    for star in stars:
        choices=[]
        for signed in star:
            v=abs(signed)
            choices.append(powered_slots(2,counts[v],1))
            counts[v]+=1
        rules.append(choices)
    scored=0
    compressed=list(smooth_sections(stars,1))
    assert sum(w for _,_,w in compressed)==len(stars)*16**4
    weighted_occurrence=Counter()
    for j,(star,choices) in enumerate(zip(stars,rules)):
        for slots in product(*choices):
            weight=prod(c[x] for c,x in zip(choices,slots))
            for v,x in zip(map(abs,star),slots):
                weighted_occurrence[v,x]+=weight
    assert set(weighted_occurrence.values())=={16**4}
    for _ in range(128):
        bits={(v,j):rng.randrange(2) for v,j in weighted_occurrence}
        expected_raw = F(0)
        total = 0
        error = F(0)
        for star,choices in zip(stars,rules):
            global_false,local_false=[],[]
            for v,ends in zip(star,choices):
                whole=F(sum(bits[abs(v),y]==int(v<0) for y in range(4)),4)
                local=F(sum(w*(bits[abs(v),y]==int(v<0)) for y,w in ends.items()),16)
                error+=abs(whole-local)
                global_false.append(whole)
                local_false.append(local)
            # Half-degree one costs one exactly when both pairs are critical.
            expected_raw += prod(global_false)
            direct = 0
            for slots in product(*choices):
                weight=prod(c[x] for c,x in zip(choices,slots))
                word={abs(v):bits[abs(v),t] for v,t in zip(star,slots)}
                direct+=weight*star_loss(star,word)
                scored+=1
            assert F(direct,16**4)==prod(local_false)
            total+=direct
        packed={1+4*(v-1)+j:b for (v,j),b in bits.items()}
        assert sum(w*star_loss(star,packed) for _,star,w in compressed)==total
        assert abs(F(total,16**4)-expected_raw)<=error
    return scored,len(weighted_occurrence)


def palette_controls(rng):
    exact=find_palette(3,2,1,1,2,3,F(2,9))
    assert exact is not None and rectangle_error(exact[0],3)==F(2,9)
    assert find_palette(3,2,1,1,3,3,F(2,9)) is None
    polygon=[(i,(i+d)%5) for d in (1,2) for i in range(5)]
    assert girth(polygon)==6
    discrepancy=rectangle_error(polygon,5)
    assert 0<discrepancy<F(1,4)
    layers=[]
    for color in range(3):
        per_color=[]
        for _ in range(2):
            columns=[]
            for pos in range(4):
                perm=list(range(401))
                rng.shuffle(perm)
                columns.append(perm)
            per_color.append(columns)
        layers.append(per_color)
    raw=sample_table(layers)
    trimmed=trim_table(raw,2)
    assert 0<len(trimmed[0])<len(raw[0]) and len({len(t) for t in trimmed})==1
    template=tagged_graph(trimmed)
    assert all(tree_ball(template,v,2) for v in template if isinstance(v,tuple))
    # A simple four-row cycle is removed even if palette labels are reused in several colors.
    cycle=[[(0,1,4,5),(2,3,6,7)],[(1,2,8,9),(0,3,10,11)]]
    assert not tree_ball(tagged_graph(cycle),("r",0,0),4)
    assert trim_table(cycle,4)==[[],[]]
    return discrepancy,len(trimmed[0]),sum(len(t) for t in raw)


def line_fixture(half, prime):
    k=4*half
    stars=[tuple((-1 if j%7==2 else 1)*(j+1) for j in range(k)),
           tuple((-1 if j%4==0 else 1)*(j+1) for j in range(k))]
    table=[ [tuple(prime*j+((slope*j+intercept)%prime) for j in range(k))
             for intercept in range(prime)] for slope in (0,1)]
    # Each palette site meets at most one line of a given direction. Lines meet at most once.
    for a,b in combinations(table[0]+table[1],2):
        assert len(set(a)&set(b))<=1
    palette=tagged_graph(table)
    assert all(tree_ball(palette,("r",c,j),3) for c in (0,1) for j in range(prime))
    return stars,table


def immersion_and_prints(rng):
    native_count=0
    literal_count=0
    nested=0
    for half,prime in ((1,5),(2,11),(15,61)):
        stars,table=line_fixture(half,prime)
        entries=lift_table(stars,table,prime**2)
        assert distinct_star_colors(stars)==[0,1]
        # Distinct slopes meet once at a slot in range. The surviving graph is connected.
        realized=Counter(abs(v) for _,star in entries for v in star)
        assert set(realized.values())=={2} and 4*half>prime//2
        used_by_site={}
        for parent,star in entries:
            tmpl=tuple((abs(v)-1)%(prime**2) for v in star)
            assert tmpl in table[parent]
            for v in map(abs,star):
                addressed=used_by_site.setdefault(v,set())
                assert (parent,tmpl) not in addressed
                addressed.add((parent,tmpl))
                nested+=1
        rows=ordinary_rows(entries)
        pairs=Counter(tuple(sorted(pair)) for row in rows for pair in combinations(map(abs,row),2))
        assert max(pairs.values())==1
        pivots={abs(row[0]) for row in rows}
        assert all(Counter(row[0] for row in rows)[v]==half for v in pivots)
        if half<15:
            assert girth([tuple(map(abs,row)) for row in rows])>=8
        for trial in range(4):
            base={v:1 for v in range(1,4*half+1)}
            raw={v:(base[(v-1)//(prime**2)+1] if trial==0 else rng.randrange(2))
                 for v in used_by_site}
            word=optimal_word(rows,raw)
            observed=literal_score(rows,word)
            assert observed==sum(star_loss(star,raw) for _,star in entries)
            if trial==0:
                assert observed==prime*sum(star_loss(star,base) for star in stars)==0
            literal_count+=len(rows)
            if trial in (0,1):
                for decorated in (False,True):
                    printed=[r for block in print_native(rows,decorated)[2] for r in block]
                    shuffled,names=transformed(printed,rng)
                    full=lift_named_word(rows,word,decorated)
                    assert literal_score(shuffled,{abs(v):full[u]^(v<0) for u,v in names.items()})==observed
                    native_count+=len(printed)
    four_cycles=[]
    for decorated in (False,True):
        rows=print_native([(1,2,3)],decorated)[2][0]
        pairs=Counter(tuple(sorted(pair)) for row in rows for pair in combinations(map(abs,row),2))
        four_cycles.append(sum(comb(m,2) for m in pairs.values()))
    assert four_cycles==[48,81]
    return nested,literal_count,native_count,four_cycles


def reverse_controls(rng):
    count=0
    for half in (1,2,3):
        k=4*half
        for _ in range(4):
            probabilities={v:F(rng.randrange(6),5) for v in range(1,k+1)}
            stars=[]
            for _ in range(3):
                sequence=rng.sample(range(1,k+1),k)
                stars.append([v*rng.choice((1,-1)) for v in sequence])
            exact=[F(0) for _ in stars]
            for values in product((0,1),repeat=k):
                word=dict(enumerate(values,1))
                weight=prod(p if word[v] else 1-p for v,p in probabilities.items())
                for j,star in enumerate(stars):
                    exact[j]+=weight*star_loss(star,word)
                count+=len(stars)
            assert exact==[product_price(star,probabilities) for star in stars]
            word,spent,mean=round_product(stars,probabilities)
            assert spent==sum(star_loss(star,word) for star in stars)<=mean==sum(exact)
    from balanced_pivot_degree_reduction import common_price
    eta=F(1,1<<25)
    endpoint=F(1,4)-F(1,1<<14)
    assert common_price(15,endpoint)>F(3,32)*(1+F(1,960))+10*eta
    assert endpoint/2+32*eta<F(1,8)-4*eta
    return count,float(common_price(15,endpoint))


def main():
    rng=Random(202611290703)
    print("Weighted exterior-cloud sections and occurrence totals",cloud_controls(rng))
    print("Exact palette box error, retained rows per color and raw tuples",palette_controls(rng))
    print("Local immersion checks, old rows, complete native rows and private cycles",immersion_and_prints(rng))
    print("Reverse literal product scores and critical endpoint price",reverse_controls(rng))


if __name__=="__main__":
    main()
