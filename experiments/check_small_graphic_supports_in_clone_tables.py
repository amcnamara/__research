"""Check small-support cycle and cut spaces on literal labelled multigraphs."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb


def components_and_rank(n, edges):
    parent = list(range(n))

    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    rank = 0
    for a,b in edges:
        u,v = root(a),root(b)
        if u != v:
            parent[u] = v
            rank += 1
    return [root(i) for i in range(n)],rank


def graph_suite(tree, tours, chords, width, sample_size):
    n = 1+max(u for edge in tree+chords for u in edge)
    pieces = []
    for walk in tours:
        assert walk[0] == walk[-1]
        traversed = [tuple(sorted(edge)) for edge in zip(walk,walk[1:])]
        for start in range(0,len(traversed),width):
            pieces.append(set(traversed[start:start+width]))
    assert set().union(*pieces) == set(tree)
    label = {}
    for i,piece in enumerate(pieces):
        for edge in piece:
            for v in edge:
                label.setdefault(v,i)
    b = len(pieces)
    assert 2 <= sample_size <= b
    eligible_sum = 0
    samples = 0
    for choice in combinations(range(b),sample_size):
        chosen = set(choice)
        forest = set().union(*(pieces[i] for i in choice))
        kept = [(u,v) for u,v in chords if label[u] in chosen and label[v] in chosen]
        edges = list(forest)+kept
        _,rank = components_and_rank(n,edges)
        assert len(edges)-rank >= len(kept)-sample_size
        assert len(forest) <= width*sample_size
        eligible_sum += len(kept)
        samples += 1
    expected = sum(F(sample_size,b) if label[u]==label[v]
                   else F(sample_size*(sample_size-1),b*(b-1)) for u,v in chords)
    assert samples == comb(b,sample_size)
    assert F(eligible_sum,samples) == expected
    return samples


def cut_suite(n, edges):
    comps,rank = components_and_rank(n,edges)
    grouped = defaultdict(list)
    for v,c in enumerate(comps):
        grouped[c].append(v)
    vertices = [v for members in grouped.values() for v in members[1:]]
    assert len(vertices) == rank
    stars = [sum(1 << j for j,(a,b) in enumerate(edges) if (a==v) != (b==v))
             for v in vertices]
    images = {0}
    for star in stars:
        shifted = {v^star for v in images}
        assert images.isdisjoint(shifted)
        images.update(shifted)
    assert sum(star.bit_count() for star in stars) <= 2*len(edges)
    checks = 0
    for r in range(min(4,rank)+1):
        for subset in combinations(stars,r):
            support = 0
            for v in subset:
                support |= v
            assert support.bit_count() <= sum(v.bit_count() for v in subset)
            checks += 1
    return checks


def main():
    path = list(range(22))
    path_tree = list(zip(path,path[1:]))
    path_chords = [(i,(i+d)%22) for i in path for d in (0,3,5,5,7)]
    tours = [path+path[-2::-1]]
    tested = graph_suite(path_tree,tours,path_chords,4,4)
    leaves = list(range(1,22))
    star_tree = [(0,j) for j in leaves]
    star_walk = [0]+[v for j in leaves for v in (j,0)]
    tested += graph_suite(star_tree,[star_walk],path_chords,5,3)
    split_tree = [(i,i+1) for i in range(7)]+[(i,i+1) for i in range(8,15)]
    split_walks = [[q+i for i in list(range(8))+list(range(6,-1,-1))] for q in (0,8)]
    split_chords = [(q+i,q+(i+d)%8) for q in (0,8) for i in range(8) for d in (0,2,3,3)]
    tested += graph_suite(split_tree,split_walks,split_chords,4,4)
    cut_tests = cut_suite(16,split_tree+split_chords)
    print(f"{tested:,} labelled tour samples and {cut_tests:,} cut supports, "
          "including loops, parallel edges and two components")


if __name__ == "__main__":
    main()
