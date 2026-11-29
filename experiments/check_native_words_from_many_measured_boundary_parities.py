"""Recover one native word on a clique of separately priced, incompatible boundary parities."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

from check_one_shared_comparison_on_joined_fano_graph_parts import attach_comparison_planes, special_pairs
from check_pinned_graph_words_on_connected_fano_and_clique_stars import padded_clique
from check_sat_loss_at_five_row_junctions import print_native
from check_whole_star_interface_words_on_connected_strips import literal_loss
from decoding_exterior_differences_from_three_shared_sites import difference_votes
from eliminating_local_planes_before_a_weighted_star_graph_cut import (
    MeasuredSeries, PacketStars, PlaneReduction, WeightedCut, native_packet_word,
)
from local_graph_cuts_after_one_shared_pivot_comparison import independent_star_parts
from rounding_graphic_whole_star_comparisons_after_parity_pins import standard_columns
from small_components_of_the_balanced_exterior import ExteriorComponents


def eval_at(a, x):
    return (a & x).bit_count() % 2


def block_loss(blocks, x):
    return sum(any(eval_at(a, x) != rhs for a, rhs in block) for block in blocks)


def plane_controls():
    costs = 0
    for port, defect in product(range(1,8), repeat=2):
        blocks = [[(a,int(copy == 0 and a == defect))] for a in range(1,8) for copy in range(2)]
        blocks += [[(8,0)], [(8^port,1)]]*3
        model = PlaneReduction(blocks)
        table, = model.tables
        assert table.boundary == port and table.prices == (1,7) and model.floor == 1
        attained = [min(block_loss(blocks,x) for x in range(16) if eval_at(port,x)==z)
                    for z in range(2)]
        assert attained == [4,7]
        chosen, _ = model.graph_word()
        assert (block_loss(blocks,chosen),eval_at(port,chosen)) == (4,0)
        unit = [min(1+z+block_loss(blocks[14:],x) for x in range(16)
                    if eval_at(port,x)==z) for z in range(2)]
        assert unit == [4,2]
        costs += 16
    flat = [[(a,b)] for a in range(1,8) for b in range(2)] + [[(8,0)],[(9,1)]]
    model = PlaneReduction(flat)
    assert model.tables[0].prices == (7,7) and ((1,0),) not in model.terms
    word, bad = model.graph_word()
    assert eval_at(1,word) == 1 and bad == 7
    two_ports = [[(a,0)] for a in (*range(1,8),8,9,16,18)]
    model = PlaneReduction(two_ports)
    assert not model.tables and model.graph_word() is None
    delta = Fraction(1, 1 << 20)
    for width, noise in ((1,Fraction(1,270)),(19,delta)):
        assert noise+delta < (Fraction(1,16*width)-Fraction(3,2048))**2
    # Fix all residual values and compare to literal minima under exactly those values.
    rng = Random(266901)
    words = 0
    for rep in range(80):
        points = list(range(1,8))
        second = [1,8,16,9,17,24,25]
        blocks = [[(a,rng.randrange(2))] for a in points+second]
        for _ in range(10):
            plane = rng.choice((points,second))
            blocks.append([(rng.choice(plane),rng.randrange(2)) for _ in range(rng.randrange(1,5))])
        if rep % 2:
            blocks.extend([[(32,0),(33,1)],[(25,0),(33,1)]])
        blocks += [[(0,1)], []]
        model = PlaneReduction(blocks)
        assert model.tables
        remaining = sorted({a for b in model.terms for a,_ in b})
        minima = {}
        for x in range(64):
            key = tuple(eval_at(a,x) for a in remaining)
            minima[key] = min(minima.get(key,len(blocks)+1),block_loss(blocks,x))
        for key, expected in minima.items():
            x = model.extend(zip(remaining,key))
            cost = model.floor + sum(w for b,w in model.terms.items()
                                     if any(eval_at(a,x)!=v for a,v in b))
            assert block_loss(blocks,x) == expected == cost
        words += 64
    return costs, words


def series_controls():
    rng = Random(52399)
    tests = words = 0
    for n in range(2,9):
        for _ in range(30):
            cols = list(range(1,min(1 << n,12)))
            rng.shuffle(cols)
            cols = cols[:rng.randrange(1,len(cols)+1)]
            requests = [(a,rng.randrange(2),rng.randrange(1,5)) for a in [0,*cols,*cols]]
            series = MeasuredSeries(requests)
            remain = tuple(series.remaining)
            actual = {}
            for x in range(1 << n):
                key = tuple(eval_at(a,x) for a in remain)
                score = sum(w for a,b,w in requests if eval_at(a,x)!=b)
                actual[key] = min(actual.get(key,score),score)
            for key, expected in actual.items():
                vals = series.extend(dict(zip(remain,key)))
                assert sum(w for a,b,w in requests if vals[a]!=b) == expected
                assert series.floor+sum(abs(c) for a,c in series.remaining.items()
                                        if vals[a]!=(c<0)) == expected
                assert any(all(eval_at(a,x)==v for a,v in vals.items()) for x in range(1 << n))
                tests += 1
        # Directly test the signed parallel and degree-two messages on every core assignment.
        for _ in range(18):
            edges = [(rng.randrange(n),rng.randrange(n),rng.randrange(2),rng.randrange(1,6))
                     for _ in range(rng.randrange(2,3*n+1))]
            cut = WeightedCut(edges)
            core = list(cut.graph)
            best = {}
            for x in range(1 << n):
                key = tuple((x >> u) & 1 for u in core)
                cost = sum(w for u,v,b,w in edges if (((x>>u)^(x>>v)) & 1)!=b)
                best[key] = min(best.get(key,cost),cost)
            for key, expected in best.items():
                bits = cut.extend(dict(zip(core,key)))
                assert sum(w for u,v,b,w in edges if bits[u]^bits[v]!=b) == expected
            words += 1 << n
    return tests, words


def distributed_input(q, seed, *, spacing=2):
    rng = Random(seed)
    macros = []
    rows, _, labels, planted = padded_clique(q, rng, None, connect_blocks=True, macro_order=macros)
    main = len(rows)//30
    h = max(v for v in range(3,q+1) if 24*comb(v,2) <= main)
    clique = list(range(59,59+h))
    address = {e:3*j for j,e in enumerate(macros)}
    selected = [address[u,v]+j for u,v in combinations(clique,2) for j in range(3)]
    k = h//3
    cycles = []
    for i,j in product(range(k), repeat=2):
        if (k*i+j) % spacing == 0:
            u, v, w = clique[i], clique[k+j], clique[2*k+(i+j)%k]
            cycles.append(tuple(address[e]+z for e in ((u,v),(u,w),(v,w)) for z in range(3)))
    wrong = {c[0] for c in cycles}
    damaged = {c[1] for c in cycles}
    ports = []
    support = 0
    for addr in selected:
        u,v = special_pairs(rows,addr)
        direction = labels[u[0]] ^ labels[u[1]]
        assert direction.bit_count()==2
        support |= direction
        ports.append((u,v,addr in wrong,addr in damaged))
    degree = Counter(abs(x) for row in rows for x in row)
    anchors = [v for v,label in labels.items() if degree[v] == 2 and not label & support]
    rng.shuffle(anchors)
    assert len(anchors) >= 127*len(ports)
    attach_comparison_planes(rows, labels, planted, ports, 2, iter(anchors), rng)
    return rows, main, h, selected, cycles


def largest_plane_part_after_one_pin(columns, planes):
    points = tuple(dict.fromkeys(columns))
    idx = {a:i for i,a in enumerate(points)}
    least = len(planes)
    for pin in (0,*points):
        lead = 1 << max(0,pin.bit_length()-1)
        reduced = [a ^ (pin if a & lead else 0) for a in points]
        groups = independent_star_parts(reduced, range(len(points)))
        part = {name:j for j,g in enumerate(groups) for name in g}
        count = Counter()
        for plane in planes:
            places = [idx[a] for a in plane]
            image = {reduced[i] for i in places}
            if 0 not in image and len(image)==7:
                assert len({part[i] for i in places})==1
                count[part[places[0]]] += 1
        least = min(least,max(count.values()))
    return len(points)+1, least


def word_controls():
    receipts = []
    natives = 0
    for q in (6,10,16):
        rows, main, h, selected, cycles = distributed_input(q, 91100+q)
        model = PacketStars(rows)
        assert len(ExteriorComponents(rows).sites)==1
        assert all(len(block)==1 for block in model.stars.reduced)
        assert not difference_votes(model.stars.groups)[1]
        reduced = model.reduction
        t, j = len(selected), len(cycles)
        assert len(reduced.tables)==t and reduced.floor==j
        assert Counter(tuple(sorted(a.prices)) for a in reduced.tables)=={(0,8):t-j,(1,7):j}
        assert len(set(i for cycle in cycles for i in cycle))==9*j
        planes = [tuple(model.standard[main+18*i+z] for z in (0,1,3,5,6,7,8))
                  for i in range(t)]
        pins, largest = largest_plane_part_after_one_pin(model.standard, planes)
        assert largest==t-1
        ans = model.solve()
        assert ans.bad == 3*j and 16*ans.bad < len(model.stars.groups)
        assert literal_loss(rows,ans.word)==ans.cost and 32*ans.cost < 3*len(rows)
        s = [model.standard[i] for i in selected]
        boundary = {table.boundary:table for table in reduced.series.tables}
        assert all(a in boundary and boundary[a].weight==2 for a in s)
        _, rank = standard_columns(s)
        assert rank==2*comb(h,2)+h-1
        # In each signed cycle the preferred measured host parities have odd syndrome.
        for cycle in cycles:
            label = rhs = 0
            for ind in cycle:
                a = model.standard[ind]
                label ^= a
                rhs ^= boundary[a].preferred
            assert label==0 and rhs==1
        addr = {u:i for i,u in enumerate(selected)}
        for cycle in cycles:
            for ind, positions in ((cycle[0],(0,2,4)),(cycle[1],(0,9))):
                mask, bit = (model.stars.original[ind][0] if len(positions)==3 else (0,0))
                for pos in positions:
                    a,b = model.stars.original[main+18*addr[ind]+pos][0]
                    mask ^= a
                    bit ^= b
                assert (mask,bit)==(0,1)
        receipts.append((q,h,t,rank,pins,largest,j,ans.bad,ans.cost))
        if q==6:
            rng = Random(602722)
            for decorated in (False,True):
                _, last, blocks = print_native(rows,decorated)
                gauge = [rng.randrange(2) for _ in range(last+1)]
                native = []
                for block in blocks:
                    for clause in block:
                        row = [-v if gauge[abs(v)] else v for v in clause]
                        rng.shuffle(row)
                        native.append(tuple(row))
                rng.shuffle(native)
                actual = native_packet_word(native)
                assert actual.bad==3*j and set(actual.word)=={abs(v) for row in native for v in row}
                assert literal_loss(native,actual.word)==actual.cost and 32*actual.cost<3*len(rows)
                natives += len(native)
    return receipts, natives


if __name__=="__main__":
    print("Conditional Fano costs, unit-weight reversals and full-word trials",plane_controls(),flush=True)
    print("Measured series minima and actual signed graph trials",series_controls(),flush=True)
    print("Clique, boundary clique, ports, rank, single pins, surviving planes, cycles, bad, loss; native clauses",
          word_controls())
