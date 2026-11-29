"""Physical tensor contraction and exact finite-precision checks for the unpinned counting ring."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product

import networkx as nx
import numpy as np

from check_four_cycle_precolorings_with_constant_permission_pins import (
    punctured_dual, sources, subdivide, vertex_extensions)
from four_cycle_precolorings_with_constant_permission_pins import TriangulatedDisk, pattern
from four_terminals_for_pinned_plane_matchings import edge
from one_unpinned_count_for_a_four_cycle_precoloring import (
    UnpinnedCountRing, count_from_spectrum, read_counts, spectrum)
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from planar_four_terminal_coloring_relations import primitives
from regular_completions_on_half_clique_permissions import color_from_half_set, half_set_from_color


def contract(graph,pins=()):
    """Contract literal degree-three vertex tensors over actual named physical edges."""
    net = graph.copy()
    values = np.zeros((3,3,3),dtype=object)
    for order in permutations(range(3)):
        values[order] = 1
    labels = {v:tuple(edge(v,w) for w in graph[v]) for v in graph}
    scopes = {v:set(slots) for v,slots in labels.items()}
    marked = frozenset(pins)
    if not marked<=set().union(*scopes.values()):
        raise ValueError("pin outside the physical graph")
    tensors = dict.fromkeys(graph,values)
    for v in graph:
        if marked & scopes[v]:
            tensor = values.copy()
            for slot,e in enumerate(labels[v]):
                if e in marked:
                    indexer = [slice(None)]*3
                    indexer[slot] = 2
                    tensor[tuple(indexer)] = 0
            tensors[v] = tensor
    index = max(graph)+1
    widest = 3
    while len(net)>1:
        def cost(pair):
            i,j = pair
            common = len(scopes[i]&scopes[j])
            return len(scopes[i])+len(scopes[j])-2*common,-common,i,j
        i,j = min(net.edges,key=cost)
        shared = sorted(scopes[i]&scopes[j])
        left,right = labels.pop(i),labels.pop(j)
        axes = ([left.index(e) for e in shared],[right.index(e) for e in shared])
        joined = np.tensordot(tensors.pop(i),tensors.pop(j),axes=axes)
        labels[index] = tuple(e for e in left+right if e not in shared)
        scopes[index] = scopes.pop(i)^scopes.pop(j)
        assert len(labels[index])==len(scopes[index])==joined.ndim
        tensors[index] = joined
        widest = max(widest,joined.ndim)
        nearby = (set(net[i])|set(net[j]))-{i,j}
        net.remove_nodes_from((i,j))
        net.add_node(index)
        net.add_edges_from((index,k) for k in nearby)
        index += 1
    return tensors[index-1].item(),widest


PRECOLORS = ((0,1,0,1),(0,1,0,2),(0,1,2,3),(0,1,2,1))


def profile(source):
    return tuple(sum(1 for _ in vertex_extensions(source,b)) for b in PRECOLORS)


def transfer_spectrum():
    basis = list(product(range(3),repeat=2))
    gram = [[int(i==j) for j in range(9)] for i in range(9)]
    def mult(left,right):
        return [[sum(x*y for x,y in zip(row,col,strict=True)) for col in zip(*right)] for row in left]
    for name in ("square","cube"):
        p = primitives()[name]
        t = p.table(p.selector(()))
        matrix = [[t.get((a,b,d,c),0) for c,d in basis] for a,b in basis]
        gram = mult(gram,matrix)
    vectors = []
    def vector(pairs):
        return [pairs.get(b,0) for b in basis]
    vectors.append((8,vector({(i,i):1 for i in range(3)})))
    for i in (1,2):
        vectors.append((2,vector({(0,0):1,(i,i):-1})))
    for a,b in ((0,1),(0,2),(1,2)):
        for sign,r in ((1,4),(-1,2)):
            vectors.append((r,vector({(a,b):1,(b,a):sign})))
    for r,v in vectors:
        assert [sum(x*y for x,y in zip(row,v)) for row in gram]==[r*x for x in v]
    for i,(_,left) in enumerate(vectors):
        for j,(_,right) in enumerate(vectors):
            inner = sum(x*y for x,y in zip(left,right,strict=True))
            expected = (3 if i==0 else 2) if i==j else int({i,j}=={1,2})
            assert inner==expected
    assert len(vectors)==9  # the only coupled Gram block has determinant three
    counts = Counter()
    for a,b,c in product(range(9),repeat=3):
        d = a+c-b
        if d not in range(9):
            continue
        q = a,b,c,d
        vals = spectrum(q)
        for h in (7,8,9):
            total = count_from_spectrum(vals,h)
            assert read_counts(total,h,8)==q
            counts["digit tests"] += 1
        counts["negative last coefficient"] += int(vals[2]<0)
    print("exact named eigenvectors",len(vectors),dict(counts))


def precision_pair(extra):
    rows,outer = punctured_dual(nx.circular_ladder_graph(5))
    # Insert the seven remaining triangular faces of an octahedron in one face,
    # then insert a degree-three vertex to match both source sizes exactly.
    negative = rows.copy()
    a,b,c = negative.pop(0)
    top = max(v for r in rows for v in r)+1
    negative.extend(r for r in product((a,top),(b,top+1),(c,top+2)) if r!=(a,b,c))
    negative = TriangulatedDisk.from_triangles(subdivide(negative,extra+1),outer)
    connected = rows.copy()
    rename = {outer[0]:outer[0],outer[1]:outer[3],outer[2]:outer[2]}
    for v in sorted({v for r in rows for v in r}-rename.keys()):
        rename[v] = top
        top += 1
    connected.extend(tuple(rename[v] for v in t) for t in rows)
    positive = TriangulatedDisk.from_triangles(subdivide(connected,extra),(*outer[:3],rename[outer[3]]))
    assert len(negative.triangles)==len(positive.triangles)==16+2*extra
    assert len(negative.vertices)==len(positive.vertices)==11+extra
    return negative,positive


def physical():
    totals = Counter()
    for name,source in sources():
        p = profile(source)
        v = spectrum(p)
        for h in (1,2,2*(len(source.vertices)-4)+4):
            ring = UnpinnedCountRing(source,h)
            count,width = contract(ring.graph)
            assert count>0 and count==count_from_spectrum(v,h)
            assert nx.check_planarity(ring.graph)[0]
            if 1<<h>10*ring.extension_bound:
                assert ring.decode(count)==p
            totals["queried physical vertices"] += len(ring.graph)
            totals["direct contractions"] += 1
            totals["maximum intermediate legs"] = max(totals["maximum intermediate legs"],width)
        print("all unpinned spectra and final exact count",name,v,count)
    for extra in (0,3,8):
        pair = precision_pair(extra)
        answers = []
        for yes,source in enumerate(pair):
            p = profile(source)
            assert spectrum(p)==(16,16,4 if yes else -8)
            assert p[0]==8*yes
            ring = UnpinnedCountRing(source)
            h = ring.repeats
            target,width = contract(ring.graph)
            assert ring.decode(target)==p
            answers.append(target)
            example = next(w for b in PRECOLORS for w in vertex_extensions(source,b))
            color = ring.lift_unconditioned(example)
            factor,half = half_set_from_color(ring.graph,color)
            assert color_from_half_set(ring.graph,factor,half)==color
            if extra==0:
                word,rows,loss = packed_native_word(len(ring.graph),half,factor)
                assert loss==0
                totals["full native bits"] += word.sites
                totals["full perfect native rows"] += rows
                del word
            totals["queried physical vertices"] += len(ring.graph)
            totals["direct contractions"] += 1
            totals["maximum intermediate legs"] = max(totals["maximum intermediate legs"],width)
        small,big = answers
        tol = Fraction(big-small,big+small)
        assert big-small==60*(1<<h)
        assert tol==Fraction(15,8*4**h+24*2**h-5)
        assert (1+tol)*small==(1-tol)*big
        print("paired precolor",h,len(ring.graph),small,big,"touching relative tolerance",tol)
    print("physical totals",dict(totals))


if __name__=="__main__":
    transfer_spectrum()
    physical()
