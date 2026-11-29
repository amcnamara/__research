"""Test conditioned arms, all three-pin obstructions, and native witnesses on nontrivial join trees."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

import networkx as nx
import numpy as np

from fixed_kempe_pins_on_dodecahedron_trees import DodecaTree, equal_color_matrix, star
from kempe_reachability_on_pinned_dodecahedron_chains import CELL, EDGES, DodecaChain, local_words
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from regular_completions_on_half_clique_permissions import factor_cycles, half_set_from_color


def chain(count):
    return DodecaTree(count,((i,i+1,19,12,(2,1,0)) for i in range(count-1)))


def binary_tree(count,rng):
    joins = []
    for c in range(1,count):
        order = tuple(rng.sample(range(3),3))
        joins.append(((c-1)//2,c,(5,12)[(c-1)%2],0,order))
    return DodecaTree(count,joins)


def local_probabilities():
    charts = local_words()
    matches = Counter(sum(w[a] == w[b] for w in charts) for a,b in combinations(EDGES,2))
    assert matches == {0:60,2:135,4:180,6:60}
    stars = {frozenset(star(v)) for v in CELL}
    triples = Counter()
    for pins in combinations(EDGES,3):
        count = sum(len({w[e] for e in pins}) < 3 for w in charts)
        assert (count == 0) == (frozenset(pins) in stars)
        triples[count] += 1
    assert triples == {0:20,4:180,6:1040,8:2280,10:540}
    matrices = set()
    for v,u in product(CELL,repeat=2):
        for order in permutations(star(u)):
            mat = equal_color_matrix(star(v),order)
            assert all(sum(row) == 10 for row in (*mat,*zip(*mat)))
            for i,e in enumerate(star(v)):
                for j,f in enumerate(order):
                    assert (mat[i][j] == 10) == (e == f)
            matrices.add(mat)
    # Cover every support change with the exact mass available to each newly occupied site.
    transitions = 0
    for mat in matrices:
        for k in (1,2,3):
            for active in combinations(range(3),k):
                mass = [sum(mat[i][j] for i in active) for j in range(3)]
                positive = [n for n in mass if n]
                assert len(positive) >= k
                if len(positive) == k:
                    assert min(positive) == 10
                elif k == 1 and len(positive) == 3:
                    assert min(positive) >= 2
                else:
                    assert min(positive) >= 4
                transitions += 1
    return dict(edge_pairs=matches,three_pin_counts=triples,matrices=len(matrices),support_changes=transitions)


def all_triples_and_paths():
    rng = Random(4842)
    ytree = DodecaTree(4,((0,1,0,2,(2,1,0)),(0,2,5,9,(1,0,2)),(0,3,12,7,(2,0,1))))
    result = Counter()
    for tree in (chain(1),chain(2),chain(3),ytree):
        assert nx.check_planarity(tree.graph)[0]
        edges = sorted(tree.owner)
        classes = 10**tree.count
        words = np.empty((len(edges),classes),dtype=np.uint8)
        for j,keys in enumerate(product(range(10),repeat=tree.count)):
            w = tree.lift(keys)
            words[:,j] = [w[e] for e in edges]
        eq = {}
        for i,j in combinations(range(len(edges)),2):
            packed = np.packbits(words[i] == words[j],bitorder="little")
            mask = int.from_bytes(packed.tobytes(),"little")
            eq[i,j] = mask
            observed = Fraction(mask.bit_count(),classes)
            assert tree.coincidence(edges[i],edges[j]) == observed
            assert not observed or observed >= Fraction(4,25)
            result["endpoint probabilities"] += 1
        bad = {frozenset(part[e] for e in star(v)) for part in tree.parts for v in CELL}
        for i,j,k in combinations(range(len(edges)),3):
            pins = frozenset((edges[i],edges[j],edges[k]))
            num = (eq[i,j]|eq[j,k]|eq[i,k]).bit_count()
            assert (num == 0) == (pins in bad) and (not num or 5*num >= 2*classes)
            result["complete three-edge tests"] += 1
        for k in range(10):
            for _ in range(4):
                idx = sorted(rng.sample(range(len(edges)),k))
                pins = [edges[i] for i in idx]
                absent = np.stack([np.all(words[idx] != c,axis=0) for c in range(3)])
                reach = int(np.count_nonzero(np.any(absent,axis=0)))
                named = 2*int(np.count_nonzero(absent))
                assert tree.class_counts(pins) == (reach,named,classes)
                returned = tree.completion(pins)
                assert (returned is not None) == bool(reach)
                if returned is not None:
                    factor,_ = half_set_from_color(tree.graph,returned)
                    assert set(pins) <= factor
                result["brute subtree counts"] += 1
        result["complete normalizations"] += classes
    t = chain(2)
    assert t.coincidence((0,1),(29,30)) == Fraction(4,25)
    tight = ((1,8),(3,31),(18,30))
    assert len(set(sum(tight,()))) == 6 and set(tight) <= DodecaChain(2).reference
    assert t.class_counts(tight)[0] == 40
    return dict(result)


def sparse_constraints():
    rng = Random(6620)
    result = Counter()
    for length in (9,26,75,160):
        g = binary_tree(length,rng)
        edges = sorted(g.owner)
        native_stars = {frozenset(part[e] for e in star(v)) for part in g.parts for v in CELL}
        for k in (1,2,3,4,8,16):
            for _ in range(8):
                pins = frozenset(rng.sample(edges,k))
                reach,named,total = g.class_counts(pins)
                assert 2*reach <= named <= 6*reach
                if k <= 2:
                    assert reach == total
                if k == 3:
                    assert (not reach) == (pins in native_stars) and (not reach or 5*reach >= 2*total)
                if reach:
                    marked = {g.owner[e][0] for e in pins}
                    root = min(marked)
                    live = set().union(*(nx.shortest_path(g.tree,root,i) for i in marked))
                    core = marked | {v for v,d in g.tree.subgraph(live).degree if d >= 3}
                    bound = Fraction(1,10**len(core))*Fraction(4,25)**(len(core)-1)
                    assert Fraction(reach,total) >= bound
                result["fixed-pin probability bounds"] += 1
        result["largest tree"] = length
    return dict(result)


def physical_endpoints():
    rng = Random(88243)
    result = Counter()
    for count in (2,5,12):
        t = chain(count)
        registered = DodecaChain(count)
        if count == 2:
            pins = {(1,8),(3,31),(18,30)}
            assert t.class_counts(pins)[0] == 40
        else:
            pins = set(rng.sample(sorted(registered.reference),3))
        assert pins <= registered.reference and any(len(r)%2 for r in factor_cycles(len(t.graph),registered.reference))
        w = t.completion(pins)
        factor,half = half_set_from_color(t.graph,w)
        word,rows,loss = packed_native_word(len(t.graph),half,factor)
        assert pins <= factor and word.sites > 0 and loss == 0
        result["perfect native rows"] += rows
        result["complete native words"] += 1
        seam = set(registered.seams[0])
        assert not t.class_counts(seam)[0] and t.completion(seam) is None
        pentagon = (0,1,8,9,10)
        cycle = {tuple(sorted((t.sites[0,a],t.sites[0,b]))) for a,b in zip(pentagon,pentagon[1:]+pentagon[:1])}
        assert cycle <= registered.reference
        assert not t.class_counts(cycle)[0] and t.completion(cycle) is None
        result["seam and legal five-pin obstructions"] += 2
    return dict(result)


if __name__ == "__main__":
    for test in (local_probabilities,all_triples_and_paths,sparse_constraints,physical_endpoints):
        print(test.__name__,test(),flush=True)
