"""Check exact colored costs, matching-preserving padding and signed native witnesses."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from random import Random

import networkx as nx
import z3

from check_compact_sat_words_from_four_row_cores import received_trace
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from compact_sat_words_from_three_row_cores import mode_rows
from odd_right_labels_for_conditioned_folded_sat_queries import local_word
from rainbow_matchings_in_the_compact_sat_source import (
    TABLE, RainbowSource, cubic_regularization, cycle_word, extract_matching, printed_rows, rainbow_word,
)


def color_table():
    sites = [tuple(range(3*i+1, 3*i+4)) for i in range(3)]
    rows = [r for s in sites for r in mode_rows(*s)]
    rows += [(s[1], s[2], sites[(i+1) % 3][1]) for i, s in enumerate(sites)]
    rows.append(tuple(s[2] for s in sites))
    prices = defaultdict(list)
    distances = defaultdict(list)
    for bits in product(range(2), repeat=9):
        price = literal_score(rows, dict(enumerate(bits, 1)))
        key = tuple(bits[::3])
        prices[key].append(price)
        internal = sum(bits[i] and any(bits[i+1:i+3]) for i in (0,3,6))
        distances[key].append(price+2*internal)
    assert all(min(v) == max(0,sum(s)-1) for s, v in prices.items())
    assert all(min(v) == (0,0,1,4)[sum(s)] for s, v in distances.items())
    return [min(prices[s]) for s in sorted(prices)], [min(distances[s]) for s in sorted(prices)]


def cube_padding():
    internal = [(x,y,TABLE[x][y]) for x,y in product(range(3), repeat=2) if (x,y)!=(0,0)]
    checked = 0
    for mask in range(256):
        chosen = [t for i,t in enumerate(internal) if mask >> i & 1]
        for a,b in product(range(2),repeat=2):
            picked = chosen + ([(-1,0,0)] if a else []) + ([(0,-1,-1)] if b else [])
            if any(len({t[j] for t in picked}) != len(picked) for j in range(3)):
                continue
            if a:
                assert 1 not in {x for x,_,_ in picked}
            checked += 1
    allowed = [p for p in permutations(range(3)) if len({TABLE[i][p[i]] for i in range(3)})==3]
    assert allowed == [(1,2,0)]
    return checked


def matching_solver(q, triples):
    bits = [z3.Bool("e%d" % i) for i in range(len(triples))]
    solver = z3.SolverFor("QF_FD")
    covered = [[], [], []]
    for j,v in product(range(3), range(q)):
        group = [bits[i] for i,t in enumerate(triples) if t[j]==v]
        if group:
            solver.add(z3.AtMost(*group, 1))
        covered[j].append(z3.Or(*group))
    for size in range(q, -1, -1):
        solver.push()
        for shore in covered:
            if size == q:
                solver.add(*shore)
            else:
                solver.add(z3.PbGe([(b,1) for b in shore], size))
        answer = solver.check()
        solver.pop()
        if answer == z3.sat:
            return size
        assert answer == z3.unsat
    raise AssertionError("the empty matching is feasible")


def matching_costs():
    histogram = Counter()
    pair_sites = [(i,j) for i,j in product(range(3),repeat=2)]
    masks = [set(i for i in range(9) if m >> i & 1) for m in range(512)]
    xy_count = [len({pair_sites[e][0] for e in s})+len({pair_sites[e][1] for e in s}) for s in masks]
    for first in combinations(range(9),3):
        rem = sorted(set(range(9))-set(first))
        for second in combinations(rem,3):
            colors = [0 if e in first else 1 if e in second else 2 for e in range(9)]
            best = min(6+len(s)-xy-len({colors[e] for e in s}) for s, xy in zip(masks,xy_count,strict=True))
            rainbow = max(len({colors[3*i+j] for i,j in enumerate(p)}) for p in permutations(range(3)))
            # In K3,3 every partial XY matching extends; a best set of distinct
            # colors in any permutation therefore gives exactly the 3DM maximum.
            d = 3-rainbow
            assert d <= 2*best and best <= 2*d
            histogram[d,best] += 1
    return histogram


def random_padding(rng):
    cases = []
    cube = tuple(s for s in product(range(2), repeat=3) if sum(s) % 2 == 0)
    sources = [(2,cube), (2,((0,0,0),(1,1,1))), (3,((0,0,0),(1,1,1),(2,2,2)))]
    for q in (2,3,4,5):
        for _ in range(3):
            trip = []
            while len(trip)<3*q:
                t = tuple(rng.randrange(q) for _ in range(3))
                if t not in trip and all(sum(e[j] == t[j] for e in trip)<3 for j in range(3)):
                    trip.append(t)
                elif len(trip)>=q and rng.random()<0.06:
                    break
            if all({e[j] for e in trip} == set(range(q)) for j in range(3)):
                sources.append((q, tuple(trip)))
    for q,trip in sources:
        n, regular = cubic_regularization(q,trip)
        original = q-matching_solver(q,trip)
        defect = n-matching_solver(n,regular)
        assert defect == original
        model = RainbowSource(printed_rows(n,regular))
        assert model.q == n == 10*q+len(trip)
        cases.append((q,n,defect))
    assert any(c[2]>0 for c in cases) and any(c[2]==0 for c in cases)
    return cases


def sharp_rounding():
    # Two parity obstructions have matching deficit two. The two chosen
    # base selections leave just Y1 of the first and Z3 of the second unseen.
    triples = [tuple(v+shift for v in t) for shift in (0,2)
               for t in product(range(2), repeat=3) if sum(t) % 2 == 0]
    base = {i for i, (x,y,z) in enumerate(triples) if (x<2 and y==0) or (x>=2 and z==2)}
    n, regular = cubic_regularization(4,triples)
    regular = list(regular)
    offset = 3*len(triples)
    crosses = list(range(offset+9, len(regular), 10))
    left = next(i for i in crosses if regular[i][1] == 1)
    right = next(i for i in crosses if regular[i][2] == 3)
    a,b = regular[left], regular[right]
    regular[left],regular[right] = (*a[:2],b[2]),(*b[:2],a[2])
    chosen = {3*i+j for i in range(len(triples)) for j in ((0,2) if i in base else (1,))}
    for start in range(offset, len(regular), 10):
        chosen.update((start, start+4, start+5))
    chosen.add(left)
    rows = printed_rows(n,regular)
    model = RainbowSource(rows)
    # Cores are created as consecutive numbered triples and then sorted by name.
    assert model.price(chosen) == literal_score(rows, model.old_word(chosen)) == 1
    assert len(extract_matching(model.triples, chosen)) == n-2
    assert n-matching_solver(n,regular) == 2
    return n,len(rows),len(chosen),1,2


def signed_pair_checks(rng):
    triples = [(i,j,(j-i) % 3) for i,j in product(range(3),repeat=2)]
    guide = [{i for i,t in enumerate(triples) if t[2]==z} for z in range(3)]
    assert all(cycle_word(triples,a,b) is None for a,b in combinations(guide,2))
    raw = printed_rows(3,triples)
    renamed, _ = transformed(raw, rng)
    model = RainbowSource(renamed)
    for mask in range(512):
        selected = {i for i in range(9) if mask >> i & 1}
        word = model.old_word(selected)
        assert literal_score(renamed,word) == model.price(selected)
        clean = model.old_word(selected,pay=False)
        labels = model.source.labels
        distance = sum(labels.weights[s]*(local_word(s, clean)^v).bit_count()
                       for s,v in labels.nearest_labels(clean).items())
        assert distance == model.label_price(selected) == literal_score(renamed,clean)
        trimmed = model.trim_full_colors(selected)
        assert model.label_price(trimmed) <= model.label_price(selected)
        assert 2*model.label_price(trimmed) <= 3*model.price(selected)
        rounded = extract_matching(model.triples,selected)
        assert all(len({model.triples[e][j] for e in rounded}) == len(rounded) for j in range(3))
        assert len(rounded) >= model.q-2*model.price(selected)
    solution, _ = rainbow_word(model.triples,model.q)
    assert literal_score(renamed,model.old_word(solution)) == 0
    return 512, len(raw)


def torus(side):
    triples = []
    for i,j in product(range(side),repeat=2):
        head = side*i+j
        for x,y in ((i,j),(i+1,j),(i,j+1)):
            triples.append((head,side*(x % side)+y % side,head))
    return side**2, tuple(triples)


def cycle_constraints(side, rng, inconsistent=False):
    graph = nx.grid_2d_graph(side,side,periodic=True)
    names = {v:i for i,v in enumerate(sorted(graph))}
    bits = {v:rng.randrange(2) for v in graph}
    ports = {v:{w:i for i,w in enumerate(sorted(graph[v]))} for v in graph}
    triples = []
    for i,(u,v) in enumerate(graph.edges):
        parity = bits[u] ^ bits[v] ^ int(inconsistent and i==0)
        for vertex,neighbor,shift in ((u,v,0),(v,u,1 ^ parity)):
            start = 4*names[vertex]
            slot = ports[vertex][neighbor]
            for bit in range(2):
                triples.append((start+slot,start+(slot+bit)%4,2*i+(bit^shift)))
    return 4*len(graph),tuple(triples)


if __name__ == "__main__":
    rng = Random(197836)
    print("Literal color-sector minima and feasible regularizer boundary matchings", color_table(), cube_padding())
    print("All 1680 balanced three-by-three colorings, 512 prices each", matching_costs())
    print("Independent SAT-solver matching deficits before/after regularization", random_padding(rng))
    print("Sharp loss-one/deficit-two connected raw input", sharp_rounding())
    print("Anonymous raw infima and the three missed two-guide unions", signed_pair_checks(rng))
    for side in (4,7):
        q,triples = torus(side)
        raw, _ = transformed(printed_rows(q,triples),rng)
        model = RainbowSource(raw)
        selected,stats = rainbow_word(model.triples,model.q)
        old = model.old_word(selected)
        assert literal_score(raw,old)==0
        print("Connected high-width cubic rare graph",side,len(raw),stats)
        if side == 4:
            print("Actual compact folded and physical witnesses",
                  received_trace(model.source,rng,core_weight=3,supplied_old=old))
    for inconsistency in (False,True):
        q, instance = cycle_constraints(3,rng,inconsistency)
        n, normalized = cubic_regularization(q,instance)
        raw, _ = transformed(printed_rows(n,normalized),rng)
        model = RainbowSource(raw)
        answer = rainbow_word(model.triples,n)
        if inconsistency:
            assert answer is None and rainbow_word(instance,q) is None
        else:
            assert answer is not None and literal_score(raw, model.old_word(answer[0]))==0
            print("Recovered cycle solution on both complete native words",
                  received_trace(model.source,rng,core_weight=3,supplied_old=model.old_word(answer[0])))
        print("Anonymous regularized signed-cycle equations",inconsistency,n,len(raw),
              None if answer is None else answer[1])
