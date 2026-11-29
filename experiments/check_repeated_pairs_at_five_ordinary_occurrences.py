"""Literal tests of five-occurrence reductions, signed couplings and the eleven-row benchmark."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import hexagonal, literal_score, transformed
from repeated_pairs_at_five_ordinary_occurrences import (
    construct, construct_printed, coupled_triangle_word, local_classes, matching_word,
    packet_split, packet_word, signed_pair_graph, small_component_word, triangle_word,
)

ELEVEN = ((-3,-4,-5), (-2,-4,-7), (-1,-6,-7), (-2,-4,7), (-1,-6,7),
          (-3,-5,6), (-2,4,5), (-1,3,6), (2,-3,5), (1,4,-5), (1,2,3))


def joined_eleven(k):
    rows = []
    for i in range(k):
        for j, row in enumerate(ELEVEN):
            values = {v: 6*i + v for v in range(1, 7)}
            values[7] = 6*k + 1 + (i if j in (1, 3) else (i - 1) % k)
            rows.append(tuple(values[abs(v)] * (1 if v > 0 else -1) for v in row))
    return rows


def pair_excess(rows):
    pairs = Counter(p for row in rows for p in combinations(sorted(map(abs, row)), 2))
    repeats = sum(count - 1 for count in pairs.values())
    sites = len({abs(v) for row in rows for v in row})
    return repeats, Fraction(len(rows),2) + repeats - sites


def packed_graph(graph, mode, rng):
    sites = {}
    for u in graph:
        for i, v in enumerate(sorted(graph[u])):
            sites[u, v] = 3*(u-1)+i+1
    rows = []
    plant = {}
    for u in graph:
        neighbors = sorted(graph[u])
        local = tuple(sites[u, v] for v in neighbors)
        plant.update(zip(local, (1, 0, 0)))
    for u in graph:
        neighbors = sorted(graph[u])
        local = tuple(sites[u, v] for v in neighbors)
        random_row = lambda variables: tuple(v*rng.choice((-1,1)) for v in variables)
        if mode == "requests":
            rows.extend((local, tuple(-v for v in local)))
        else:
            first = random_row(local)
            rows.append(first)
            if mode == "maximal cubic":
                rows.append(tuple(-v if i in (0,1) else v for i,v in enumerate(first)))
            if mode == "arbitrary":
                rows.append(random_row(local))
        for i, v in enumerate(neighbors):
            a, b = local[i], local[(i+1)%3]
            remote = sites[v,u]
            if mode == "requests":
                third = remote if plant[remote] else -remote
                rows.append((-a,b,third if i == 0 else rng.choice((-third,third))))
            else:
                rows.append(random_row((a,b,remote)))
        if mode == "distinct":
            base = 3*len(graph)+2*u-1
            rows.append(random_row((local[0],base,base+1)))
    if mode == "requests":
        assert literal_score(rows,plant) == 0
    return rows, len(graph)


def native_input(rows, rng):
    result = []
    for decorated in (False,True):
        blocks = print_native(rows,decorated)[2]
        printed, _ = transformed([row for block in blocks for row in block],rng)
        word, answer = construct_printed(printed)
        assert len(word) == len({abs(v) for row in printed for v in row})
        assert literal_score(printed,word) == answer.failures
        result.append((len(printed),answer.failures))
    return result


def binary_rows(a, b, pad):
    return [(a,b,pad), (a,b,-pad)]


def packet_controls(rng):
    signs = list(product((-1,1), repeat=3))
    atoms = 0
    for a,b in product(signs,repeat=2):
        rows = [tuple((i+1)*v for i,v in enumerate(s)) for s in (a,b)]
        if sum(u != v for u,v in zip(a,b)) % 2 == 0:
            continue
        units, left = packet_split(rows)
        assert len(units) == 1 and not left
        for bits in product(range(2), repeat=3):
            word = dict(enumerate(bits,1))
            truth = [word[abs(v)] == (v>0) for v in units[0]]
            expected = not any(truth) or (len(truth)==3 and all(truth))
            assert literal_score(rows,word) == expected
            atoms += 1
    random_words = paired_losses = 0
    for _ in range(260):
        n = rng.randrange(4,13)
        available = [v for v in range(1,n+1) for _ in range(2)]
        raw = []
        pad = n+1
        while len(set(available)) >= 3:
            k = rng.choice((2,3))
            sites = rng.sample(sorted(set(available)),k)
            for v in sites:
                available.remove(v)
            unit = [v*rng.choice((-1,1)) for v in sites]
            if k == 2:
                raw.extend(binary_rows(*unit,pad))
                pad += 1
            else:
                raw.extend((tuple(unit),tuple(-v for v in unit)))
        if not raw:
            continue
        paired = packet_word(raw)
        assert paired.expected == paired.failures == 0
        literal_budget = Counter(abs(v) for row in raw for v in row)
        for _ in range(rng.randrange(7)):
            pool = [v for v in range(1,n+1) if literal_budget[v]<5]
            if len(pool)<3:
                break
            sites = rng.sample(pool,3)
            raw.append(tuple(v*rng.choice((-1,1)) for v in sites))
            literal_budget.update(sites)
        result = packet_word(raw)
        baseline = matching_word(raw)
        assert result.failures == literal_score(raw,result.raw) <= result.expected
        assert baseline.failures == literal_score(raw,baseline.raw) <= baseline.expected
        random_words += 1
        paired_losses += paired.failures
    sharp = []
    for i in range(3):
        x, y, a, b = range(4*i+1,4*i+5)
        sharp.extend(binary_rows(x,y,a) + binary_rows(x,-y,b))
    sharp.append((-1,-5,-9))
    assert len(packet_split(sharp)[1]) == 1
    assert packet_word(sharp).expected == 1
    assert min(literal_score(sharp, dict(enumerate(bits,1)))
               for bits in product(range(2), repeat=12)) == 1
    return atoms, random_words, 1 << 12, paired_losses


def all_local_classes():
    block = (1,2,3)
    triples = list(product((-1,1),repeat=3))
    edge_signs = list(product((-1,1),repeat=2))
    histogram = Counter()
    literal_comparisons = 0
    for a,b in product(triples,repeat=2):
        central = [tuple(v*sign for v,sign in zip(block,pattern)) for pattern in (a,b)]
        for signs in product(edge_signs,repeat=3):
            sides = {i: ((u*signs[i][0],v*signs[i][1]),i+4) for i,(u,v) in
                     enumerate(((1,2),(2,3),(3,1)))}
            options = local_classes(block,central,sides)
            price = options[0][0]
            histogram[price] += 1
            assert price <= 2
            if price == 2:
                for i in sides:
                    assert {i in active for _,_,active in options} == {False,True}
            independent = []
            for tail in product(range(2),repeat=2):
                raw = (0,*tail)
                total = 0
                for flip,neighbor in product(range(2),repeat=2):
                    word = {v:raw[v-1]^flip for v in block}
                    word.update({v:neighbor for v in (4,5,6)})
                    rows = central + [(*local,remote) for local,remote in sides.values()]
                    total += literal_score(rows,word)
                independent.append(total)
                literal_comparisons += 4 * len(rows)
            assert min(independent) == price
    return sorted(histogram.items()), literal_comparisons


def eleven_controls(rng):
    spectrum = Counter(literal_score(ELEVEN, dict(enumerate(bits,1)))
                       for bits in product(range(2),repeat=7))
    assert spectrum == {1:86,2:36,3:6}
    split = joined_eleven(3)[:11]
    ports = sorted({abs(v) for row in split for v in row} - set(range(1,7)))
    pinned = []
    for bits in product(range(2),repeat=2):
        scores = []
        for inner in product(range(2),repeat=6):
            word = dict(enumerate(inner,1))
            word.update(zip(ports,bits))
            scores.append(literal_score(split,word))
        pinned.append(scores)
    assert pinned[1:] == [pinned[0]]*3 and min(pinned[0]) == 1
    rows = joined_eleven(29)
    degree = Counter(abs(v) for row in rows for v in row)
    assert max(degree.values()) == 5 and len(packet_split(rows)[1]) == 7*29
    assert pair_excess(rows)[1] > 0
    projected = nx.Graph()
    for row in rows:
        projected.add_edges_from(combinations(map(abs,row),2))
    assert nx.is_connected(projected)
    no_word = small_component_word(rows,6)
    assert no_word.failures == 29 and 32*29 < 3*len(rows)
    yes = [tuple(-v for v in row) if all(v<0 for v in row) else row for row in rows]
    assert literal_score(yes,dict.fromkeys(degree,1)) == 0
    assert all([(u*v>0) for u,v in combinations(a,2)] == [(u*v>0) for u,v in combinations(b,2)]
               for a,b in zip(rows,yes))
    signed_graph = signed_pair_graph(rows)
    matching = nx.max_weight_matching(signed_graph)
    weight = sum(signed_graph[u][v]["weight"] for u,v in matching)
    tree_weight = sum(data["weight"] for _,_,data in nx.minimum_spanning_edges(signed_graph,data=True))
    assert (weight,tree_weight) == (87,145) and matching_word(rows).failures == 29
    outcomes = native_input(rows,rng) + native_input(yes,rng)
    assert [v for _,v in outcomes] == [29,29,0,0]
    return sorted(spectrum.items()), len(pinned)*len(pinned[0]), weight, tree_weight, outcomes


def coupled_controls(rng):
    counts, physical = [], []
    for side in (3,5,8):
        for mode in ("distinct","maximal cubic","requests","arbitrary"):
            rows,t = packed_graph(nx.Graph(hexagonal(side)[0]),mode,rng)
            assert len(rows) == 5*t
            degree = Counter(abs(v) for row in rows for v in row)
            assert max(degree.values()) == 5
            if mode != "distinct":
                assert set(degree.values()) == {5}
            shuffled, _ = transformed(rows,rng)
            if mode == "distinct":
                assert len({tuple(sorted(map(abs,row))) for row in rows}) == len(rows)
                assert triangle_word(shuffled).failures == 0
            else:
                coupled = coupled_triangle_word(shuffled)
                assert coupled.expected <= Fraction(3*t,8)
                assert coupled.failures == literal_score(shuffled,coupled.raw)
                if mode == "requests":
                    assert coupled.expected == Fraction(3*t,8)
                    assert triangle_word(shuffled) is None
            if mode in ("maximal cubic","distinct"):
                assert len(packet_split(rows)[1]) == len(rows)
                assert triangle_word(shuffled).failures == 0
            repeats,excess = pair_excess(rows)
            assert excess >= 2*t
            answer = construct(shuffled)
            assert literal_score(shuffled,answer.raw) == answer.failures
            assert 32*answer.failures < 3*len(rows)
            counts.append((side,mode,repeats,answer.failures))
            if side in (3,8):
                full = native_input(rows,rng)
                assert all(32*v<3*len(rows) for _,v in full)
                physical.extend(full)
    return counts, sum(size for size,_ in physical), physical[-8:]


def nonperfect_matching_and_independent_sources(rng):
    graph = nx.Graph()
    for j in range(3):
        a,b,c,d,tip = range(2+5*j,7+5*j)
        graph.add_edges_from(combinations((a,b,c,d),2))
        graph.remove_edge(a,b)
        graph.add_edges_from(((a,tip),(b,tip),(tip,1)))
    assert len(nx.max_weight_matching(graph,maxcardinality=True)) == 7
    rows,t = packed_graph(graph,"requests",rng)
    coupled = coupled_triangle_word(rows)
    assert t == 16 and coupled.expected == Fraction(25,4)
    complete = nx.complete_graph(range(1,5))
    rows,t = packed_graph(complete,"requests",rng)
    cube = list(product(range(2),repeat=3))
    menus = ([word for word in cube if len(set(word))>1],
             [word for word in cube if sum(word)%2==1])
    results = []
    for menu in menus:
        assert all(2*sum(word[v] for word in menu)==len(menu) for v in range(3))
        histogram = Counter()
        for words in product(menu,repeat=t):
            raw = {3*i+j+1:bit for i,word in enumerate(words) for j,bit in enumerate(word)}
            histogram[literal_score(rows,raw)] += 1
        denominator = len(menu)**t
        mean = Fraction(sum(v*n for v,n in histogram.items()),denominator)
        constants = sum(len(set(word))==1 for word in menu)
        assert mean == t * (1+Fraction(constants,len(menu))) / 2
        results.append((denominator,mean))
    return coupled.expected, results


if __name__ == "__main__":
    rng = Random(184302)
    print("Packet atoms, random sources, sharp pinned word controls", packet_controls(rng), flush=True)
    print("Local price inventory and independent literal scores", all_local_classes(), flush=True)
    print("Eleven-clause spectrum, port controls, matching, forest, prints", eleven_controls(rng), flush=True)
    print("Cubic joins, printed rows and largest output costs", coupled_controls(rng), flush=True)
    print("Deficient matching and independent cell products",
          nonperfect_matching_and_independent_sources(rng), flush=True)
