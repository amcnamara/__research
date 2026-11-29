"""Score both signs of the cut transfer, nonplanar inputs and complete physical words."""

from collections import deque
from fractions import Fraction
from itertools import combinations,product
from random import Random

from check_graphic_row_syndromes_on_signed_pivot_clauses import literal_girth,path_layout,prism,scrambler
from check_sat_loss_at_five_row_junctions import print_native
from check_regular_matroids_in_one_balanced_clone_table import cycle_print
from graphic_row_syndromes_on_signed_pivot_clauses import decode,row_check
from signed_cut_decoding_when_original_rows_are_graphic import (
    conditional_cut_word,cut_errors,cut_vectors,decode_cographic,decode_printed,loss,
    rounded_word,signed_graph_word,tree_signs,
)


def graph_error_distances(columns):
    generators = set(columns)-{0}
    dist = {0:0}
    todo = deque([0])
    while todo:
        u = todo.popleft()
        for g in generators:
            v = u^g
            if v not in dist:
                dist[v] = 1+dist[u]
                todo.append(v)
    return dist


def transfer_controls():
    cases = (list(combinations(range(1,5),2)),
             [(i,j) for i in range(1,4) for j in range(4,7)],
             prism(4))
    checked = 0
    for base in cases:
        rows,_,paths = path_layout(base,8,5)
        _,_,columns,k = row_check(rows)
        raw = graph_error_distances(columns)
        n = max(max(e) for e in base)
        evaluations = {sum((((w>>(u-1))^(w>>(v-1)))&1) << j for j,(u,v) in enumerate(base))
                       for w in range(1 << n)}
        assert len(raw)==1 << k
        for t in range(1 << len(base)):
            syndrome = 0
            for j,path in enumerate(paths):
                if t >> j & 1:
                    syndrome ^= columns[path[1]]
            assert raw[syndrome]==min((ev^t).bit_count() for ev in evaluations)
            checked += 1
    return checked


def finite_cut():
    edges = [(0,1)]*8193
    targets = [0]+[1]*8192
    init = tree_signs(edges,targets)
    assert len(cut_errors(edges,targets,init))==8192
    vectors,steps = cut_vectors(edges,targets,init)
    assert vectors and steps==2
    corrected = [len(signed_graph_word(edges,targets,Random(seed))[1]) for seed in range(32)]
    assert corrected==[1]*32
    assert len(signed_graph_word(edges,targets,deterministic=True)[1])==1
    # The first score projection on this path is indefinite and requires spectral cuts.
    path = [(0,1),(1,2),(2,3)]
    vectors,steps = cut_vectors(path,[1,1,1],dict.fromkeys(range(4),0),delta=Fraction(1,8),
                              promise=Fraction(0),step_limit=300)
    assert vectors and steps==23
    assert cut_vectors([(0,1),(0,1)],[0,1],init)[0] is None
    return len(corrected),max(corrected)


def deterministic_pairs():
    vectors = {-2:(1,1,0),0:(0,1,-1),3:(1,0,1),7:(1,-1,-1)}
    edges = list(combinations(vectors,2))
    atoms = (-1,0,0,1)
    normals = list(product(atoms,repeat=3))
    for targets in product(range(2),repeat=len(edges)):
        bits = conditional_cut_word(vectors,edges,targets,atoms)
        exhaustive = sum(len(cut_errors(edges,targets,rounded_word(vectors,z))) for z in normals)
        assert len(normals)*len(cut_errors(edges,targets,bits))<=exhaustive
    return 2**len(edges)*len(normals)


def numbered():
    base = [(i,j) for i in range(1,4) for j in range(4,7)]
    rows,_,_ = path_layout(base,8,5,{0,3,8})
    signed = scrambler(rows,Random(118))
    assert decode(signed) is None
    out = decode_cographic(signed,Random(77),force_recognition=True)
    assert out is not None and out.loss<3*len(rows)/32
    micro = []
    for decorated in (False,True):
        printed = [r for block in print_native(signed,decorated)[2] for r in block]
        full,result = decode_printed(printed,Random(793))
        assert loss(printed,full)==result.loss<3*len(rows)/32
        micro.append((len(printed),result.loss))
    fn,_,_ = cycle_print(list(range(1,8)),32,7,613)
    assert decode_cographic(fn,force_recognition=True) is None
    return len(rows),literal_girth(rows),len(out.errors),out.loss,micro


if __name__=="__main__":
    print("all original-cut versus full-syndrome minima",transfer_controls())
    print("finite-normal rescues and maximum errors",finite_cut())
    print("exact signed-pair conditional-expectation comparisons",deterministic_pairs())
    print("nonplanar signed and numbered outcomes",numbered())
