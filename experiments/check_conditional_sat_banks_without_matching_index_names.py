"""Compare mixed and pure child laws on disjoint physical index pairs with the held original law."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from identifying_left_queries_from_opposite_folded_banks import ObservedBanks
from merging_differently_trimmed_queries_on_twin_sat_sites import oriented_alias_classes
from observing_signed_sat_banks_on_disjoint_index_pairs import indexed_bank_views,index_panels


def compare():
    colors = range(12)
    forward = set()
    for slots,fresh in index_panels(colors,1):
        used = {i for arm in slots for pair in arm for i in pair}
        for pair in fresh:
            filler, = combinations(sorted(set(colors)-used-set(pair)),2)
            for rotation in (0,1):
                tails = (pair,filler) if not rotation else (filler,pair)
                layout = tuple(slots[j]+(tails[j],) for j in (0,1))
                forward.add(layout)
    layouts = forward | {p[::-1] for p in forward}
    rng = Random(31473)
    masks = range(1,7)
    labels = dict(zip(product(masks,colors),rng.sample(range(101,20001),6*len(colors)),strict=True))
    gauges = {v:rng.randrange(2) for v in labels.values()}
    raw_index = {v:i for (_,i),v in labels.items()}
    base = {v:x for (x,_),v in labels.items()}
    common,private_a,private_b,right = (1,2,1),(2,3,0),(1,2,0),(4,6,0)
    source = [(5,((common,2),(private_a,1))), (3,((common,1),(private_b,2)))]
    abstract,raw,biased = Counter(),Counter(),Counter()
    for prior,choices in source:
        for left in product(choices,repeat=3):
            tokens = tuple(e for e,_ in left)+(right,)*3
            mass = prior*prod(n for _,n in left)
            abstract[(tuple(sorted(tokens[:3])),tuple(sorted(tokens[3:])))] += mass
            for slots in layouts:
                placements = slots[0]+slots[1]
                options = []
                for (i,j),(x,y,h) in zip(placements,tokens,strict=True):
                    both = []
                    for s,t in ((i,j),(j,i)):
                        a,b = labels[x,s],labels[y,t]
                        polarity = h ^ gauges[a] ^ gauges[b]
                        both.append(tuple(sorted((a,-b if polarity else b))))
                    options.append(both)
                for sample in product(*options):
                    star = tuple(sorted((tuple(sorted(sample[:3])),tuple(sorted(sample[3:])))))
                    raw[star] += mass
                    if slots in forward:
                        biased[star] += mass
    threshold = F(1,100)
    old = oriented_alias_classes(ObservedBanks(abstract),1,threshold)
    new = indexed_bank_views(raw,raw_index,1,threshold)
    single = indexed_bank_views(raw,raw_index,1,threshold,reference_only=True)
    assert len(old.fresh_laws) == len(new.laws) == 4 and new.panels == 5
    def decode(e):
        a,b,h = e
        return *sorted((base[a],base[b])),h ^ gauges[a] ^ gauges[b]
    assert single.panels == 1 and single.child_means == new.child_means and len(single.laws) == 4
    for support,law in single.laws.items():
        expected = old.fresh_laws[tuple(frozenset(map(decode,side)) for side in support)]
        assert support == single.extended[support]
        for arm,truth in zip(law,expected,strict=True):
            measured = Counter()
            for edge,mass in arm.items():
                a,b,_ = edge
                assert {raw_index[a],raw_index[b]} == {0,1}
                measured[decode(edge)] += mass
            assert measured == truth
    true_pairs = {(0,t) for t in colors if t} | {(1,2)}
    for support,law in new.laws.items():
        core = tuple(frozenset(map(decode,s)) for s in support)
        expected = old.fresh_laws[core]
        for side in (0,1):
            measured = Counter()
            for e,weight in law[side].items():
                measured[decode(e)] += weight
            assert measured == expected[side]
            for token in core[side]:
                matches = [e for e in new.extended[support][side] if decode(e) == token]
                assert len(matches) == 2*len(true_pairs)
                assert {tuple(sorted((raw_index[a],raw_index[b]))) for a,b,_ in matches} == true_pairs
    assert new.child_means == old.distinct_means and old.pure_events < old.parent_events
    withheld = indexed_bank_views(biased,raw_index,1,threshold)
    assert len(withheld.laws) == 2 and withheld.child_means == 3
    print('Observed',len(raw),'signed two-bank inventories,',len(layouts),'independent slot layouts;',
          new.panels,'index panels,',new.child_means,'distinct two-arm reference means,',
          new.pure_parents,'pure parent-extension sets;',len(new.laws),'recovered oriented laws.',flush=True)
    print('Coupling the index layout to the bank orientation leaves',len(biased),
          'measured stars and only two of the four oriented laws.',flush=True)
    for i in (*range(60,84),121,512):
        panels = list(index_panels(range(i),5))
        width = i-42
        assert len(panels) == (i-2+width-1)//width <= 4
        assert 2+(len(panels)-1)*width < i <= 2+len(panels)*width
        assert all(len({j for arm in slots for pair in arm for j in pair}) == 40 for slots,_ in panels)
        assert all((0,1) in pairs and
                   not {j for arm in slots for pair in arm for j in pair}.intersection(j for pair in pairs for j in pair)
                   for slots,pairs in panels)
        assert set().union(*(set(pairs) for _,pairs in panels)) == {(0,t) for t in range(1,i)} | {(1,2)}
    print('Sharp common-pair panel count at 60 through 83, 121 and 512 indices.',flush=True)


if __name__ == '__main__':
    compare()
