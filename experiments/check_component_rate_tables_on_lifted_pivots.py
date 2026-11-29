"""Compare nonlinear replicated rates to named word laws and score the tagged lift."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, prod
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from component_rate_tables_on_lifted_pivots import (
    basis_counts, class_menus, decode_native_tagged_word, decode_tagged_word,
    find_rate_palette, join_and_tag, lift_guarded_rows, list_component_banks, list_price,
    menu_differences, ordered_stars, packing_columns, parity_column, replica_discrepancy,
)
from critical_bias_of_independent_exterior_components import word_from_banks
from high_girth_tables_for_balanced_pivot_sources import distinct_star_colors, tagged_graph
from packing_extreme_pivot_profiles import H0, PackingPivots
from sign_complete_guarded_pivot_stars import guarded_rows
from small_components_of_the_balanced_exterior import ExteriorComponents


def smoothing():
    comparisons = 0
    for h in (1,2,3,5,8,16,31):
        for numerator in range(33):
            p = Q(numerator,32)
            probs = [comb(h,j)*p**j*(1-p)**(h-j) for j in range(h+1)]
            true = basis_counts(numerator,32)
            for key in true:
                smoothed = sum(Q(basis_counts(j,h)[key],3*h)*w for j,w in enumerate(probs))
                original = Q(true[key],96)
                assert (smoothed-original)**2<=Q(4,h)
                if key in ("one","rate"):
                    assert smoothed==original
                comparisons += 1
    # Fair alternating replicas: averaging pair rates first gives a spurious uniform class.
    marginal = [Q(1,2) if i==j else 0 for i,j in product(range(2),repeat=2)]
    assert sum(marginal)/4==Q(1,4)
    low = sum((max(0,1-4*q) for q in marginal),Q(0))/4
    up = sum(max(0,(4*q-1)/3) for q in marginal)/4
    assert low==Q(1,2) and up==Q(1,6) and (1-low-up)**30==Q(1,3**30)
    return comparisons,low/4


def joint_stacks():
    # Each integer gives the two bits on each side of one genuine named pair of clouds.
    size,h = 2,2
    tables = (((0,6,13),(2,7,15)), ((5,12,9),(10,3,14)), ((0,15,3),(0,12,15)))
    addresses = ((0,0,0,1),(1,1,0,0),(0,1,1,1))
    menus = class_menus(2)
    checks = draws = 0
    for laws in tables:
        smoothed = []
        replicas = []
        for support in laws:
            by_pair = []
            for i,j in product(range(size),repeat=2):
                p = Q(sum((x>>i)&(x>>(size+j))&1 for x in support),len(support))
                by_pair.append({key:sum(comb(h,k)*p**k*(1-p)**(h-k)*Q(basis_counts(k,h)[key],3*h)
                                        for k in range(h+1)) for key in basis_counts(0,h)})
            smoothed.append(by_pair)
            stacks = []
            for words in product(support,repeat=h):
                bits = tuple(sum(((x>>v)&1)<<r for r,x in enumerate(words)) for v in range(2*size))
                stacks.append((bits[:size],bits[size:]))
            replicas.append(stacks)
        direct = [Q(0)]*len(menus)
        for a,b in product(*replicas):
            measured = menu_differences(addresses,size,h,a+b,menus)
            direct = [x+y for x,y in zip(direct,measured)]
            draws += 1
        for ix,menu in enumerate(menus):
            full = prod(sum(c[key] for c in group)/size**2 for group,key in zip(smoothed,menu))
            local = sum(smoothed[0][i*size+j][menu[0]]*smoothed[1][k*size+l][menu[1]]
                        for i,j,k,l in addresses)/len(addresses)
            assert direct[ix]/prod(map(len,replicas)) == local-full
            checks += 1
    cube = tuple(product(range(2),repeat=4))
    assert replica_discrepancy(cube,2,1)==0
    thin = replica_discrepancy(cube[::3],2,1)
    assert 0<thin<1
    assert find_rate_palette(2,4,1,1,0,1,1,Q(1,2)) is None
    return draws,checks,thin


def finite_tables():
    rng = Random(773901)
    checks = 0
    # An arbitrary finite replica alphabet reduces to old binary rectangles by expansion.
    size,h,arity = 3,2,4
    addresses = tuple(tuple(rng.randrange(size) for _ in range(arity)) for _ in range(19))
    for _ in range(110):
        labels = tuple(tuple(rng.randrange(1<<h) for _ in range(size)) for _ in range(arity))
        hist = Counter(tuple(v[i] for v,i in zip(labels,row)) for row in addresses)
        occurrences = [Counter(side) for side in labels]
        for keyset,observed in zip(class_menus(2),menu_differences(addresses,size,h,labels,class_menus(2))):
            terms = Q(0)
            for bits in product(*(list(t) for t in occurrences)):
                weight = prod(Q(basis_counts((i&j).bit_count(),h)[key],3*h)
                              for i,j,key in zip(bits[::2],bits[1::2],keyset))
                a = Q(hist[bits],len(addresses))
                b = prod(Q(t[x],size) for t,x in zip(occurrences,bits))
                terms += weight*(a-b)
            assert terms==observed
            checks += 1
    return checks


def ring_palette(stars, cycles):
    colors = distinct_star_colors(stars)
    assert len(set(colors))==len(stars)==8
    names = [tuple(map(abs,star)) for star in stars]
    selected = names[0][::2]
    count = sum(map(len,cycles))
    cursor = count
    shared = 0
    by_color = [[] for _ in colors]
    for cycle in cycles:
        for j,parent in enumerate(cycle):
            before = (j-1)%len(cycle)
            at = {selected[before%len(selected)]:shared+before,selected[j%len(selected)]:shared+j}
            entry = []
            for v in names[parent]:
                if v in at:
                    entry.append(at[v])
                else:
                    entry.append(cursor)
                    cursor += 1
            by_color[colors[parent]].append(tuple(entry))
        shared += len(cycle)
    return by_color,cursor


def ordinary_graph(rows):
    graph = nx.Graph()
    graph.add_edges_from((~i,abs(v)) for i,row in enumerate(rows) for v in row)
    return graph


def native_words():
    rng = Random(734981)
    base = PackingPivots([(0,0,0)])
    source = tuple(guarded_rows(base.rows(half=14),1))
    stars = ordered_stars(source)
    scored = full = 0
    result = []
    for cycles in ((tuple(range(4)),tuple(range(4,8))),(tuple(range(8)),),(tuple(range(8))*2,)):
        table,size = ring_palette(stars,cycles)
        compressed = nx.Graph(tagged_graph(table))
        assert sorted(map(len,nx.cycle_basis(compressed)))==sorted(2*len(c) for c in cycles)
        rows = lift_guarded_rows(source,table,size)
        assert len(rows)==30*sum(map(len,cycles))
        augmented = join_and_tag(rows)
        graph = ordinary_graph(augmented)
        assert nx.is_connected(graph)
        lengths = sorted(map(len,nx.cycle_basis(graph)))
        assert lengths==sorted(4*len(c) for c in cycles)
        model = ExteriorComponents(augmented)
        assert all(len({abs(p) for p,_,_ in rs})==len(rs) for rs in model.by_component.values())
        for _ in range(3):
            received,_ = transformed(augmented,rng)
            assert literal_score(received,decode_tagged_word(received))==0
            scored += len(received)
        if len(cycles)==2:
            for decorated in (False,True):
                printed = [q for block in print_native(augmented,decorated)[2] for q in block]
                switched,_ = transformed(printed,rng)
                assert literal_score(switched,decode_native_tagged_word(switched))==0
                full += len(printed)
        result.append((len(rows),len(augmented),lengths))
    # The extra tag distinguishes a degree-29 old exterior from its degree-30 pivots.
    rows = [(p if j<15 else -p,100 if j==0 else 200+60*p+2*j,201+60*p+2*j)
            for p in range(1,30) for j in range(30)]
    augmented = join_and_tag(rows)
    assert sum(100 in row for row in augmented)==31
    assert literal_score(augmented,decode_tagged_word(augmented))==0
    scored += len(augmented)
    return result,scored,full


def budget():
    # Normalized output rows versus its induced core; all errors use one input size.
    for gamma in (Q(1,2),Q(1,1000),Q(1,10**10)):
        c = gamma/24400
        delta = c/10**11
        u = min(Q(1,2**25),H0*delta)/1000
        t = 10*u
        assert t+u<Q(1,2**25) and t<=H0*delta/100
        e = 3*(600*(9*H0*delta+(1+8*H0)*t)+3*u)
        assert e<=1801*delta
        assert delta+t/H0+2*u+(8+2045*7680)*e<c
    return 3


def list_certificates():
    independent = [parity_column(i) for i in range(1,1025)]
    assert all(col.bit_count()==1024 for col in independent)
    for j,column in enumerate(independent):
        assert all((column&other).bit_count()==512 for other in independent[:j])
    template = PackingPivots(())
    parent_rows = tuple(template.rows(padding=1,order=4,half=14))
    parents = 6
    base = tuple(guarded_rows(parent_rows,parents))
    packing_size = len(base)
    model = ExteriorComponents(base)
    results = []
    for marked in ((),(1,),(1,6)):
        columns = packing_columns(parent_rows,parents,marked)
        f = Q(len(marked),parents)
        assert list_price(model,columns,2048)==(f/8,(1-f)*H0)
        loss,word,price,_ = word_from_banks(model,list_component_banks(model,columns,2048))
        assert price==(1-f)*H0*len(base) and literal_score(base,word)==loss
        results.append(loss)
    # Copy the same list to retained clones, give every new private leaf its satisfying bit.
    parent_rows = tuple(PackingPivots([(0,0,0)]).rows(half=14))
    base = tuple(guarded_rows(parent_rows,1))
    table,size = ring_palette(ordered_stars(base),(tuple(range(8)),))
    core = lift_guarded_rows(base,table,size)
    tagged = join_and_tag(core)
    model = ExteriorComponents(tagged)
    old = packing_columns(parent_rows,1,(1,))
    ext = {abs(v) for _,a,b in core for v in (a,b)}
    columns = {v:old[1+(v-1)//size] if v in ext else (1<<2048)-1
               for sites in model.sites.values() for v in sites}
    expected = Q(len(core),8)+Q(len(tagged)-len(core),4)
    assert list_price(model,columns,2048)==(expected/len(tagged),0)
    return comb(1024,2),packing_size,results,len(tagged)


if __name__ == "__main__":
    print("Bernstein features and deficit lost by premature projection",smoothing(),flush=True)
    print("replicated joint laws, exact menu differences, sparse discrepancy",joint_stacks(),flush=True)
    print("finite alphabet rectangle expansions and budget margins",finite_tables(),budget(),flush=True)
    print("independent Walsh pairs, base rows, literal list outputs, tagged list rows",list_certificates(),flush=True)
    print("core/tagged rows and incidence cycle lengths, switched rows, full rows",native_words(),flush=True)
