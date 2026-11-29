"""Check coset selection, costly side constraints and the actual two-Fano print."""

from random import Random

from check_regular_matroids_in_one_balanced_clone_table import cycle_print
from check_sat_loss_at_five_row_junctions import print_native
from repairing_both_defects_of_a_nearby_graph_cut import (
    combine,correction,decode_nearby_graph,decode_printed,pinned_cut,repair_basis,span_words,
)
from signed_cut_decoding_when_original_rows_are_graphic import cut_errors,tree_signs
from signed_population_classes_on_robust_row_inputs import loss
from singer_sat_interfaces import echelon


def light_systems():
    rng = Random(526)
    checked = 0
    for n in range(2,10):
        for _ in range(14):
            checks = [rng.randrange(8) for _ in range(n)]
            light = [i for i in range(n) if rng.randrange(2)]
            basis = repair_basis(checks,light)
            solutions = {combine(checks,w) for w in span_words([1 << i for i in light])}
            for rhs in range(8):
                flips = correction(basis,rhs)
                assert (flips is not None)==(rhs in solutions)
                if flips is not None:
                    assert combine(checks,flips)==rhs
                    assert flips.bit_count()<=len(echelon(checks[i] for i in light))
                    assert all(not(flips >> i & 1) or i in light for i in range(n))
                checked += 1
    return checked


def pinned_controls():
    edges = [(2,0),(2,1)]+[(0,j) for j in range(3,2053)]+[(1,j) for j in range(2053,4103)]
    targets = [0,1]+[0]*(len(edges)-2)
    full = tree_signs(edges,targets)
    assert not cut_errors(edges,targets,full) and full[0]!=full[1]
    for i in (0,1):
        changed = dict(full)
        changed[i] ^= 1
        assert len(cut_errors(edges,targets,changed))==2051
    mask = sum(b << i for i,b in enumerate(targets))
    pinned = pinned_cut(edges,mask,{0,1},0,4103,forest_only=False)
    bits = {i:pinned >> i & 1 for i in range(4103)}
    assert bits[0]==bits[1] and len(cut_errors(edges,targets,bits))==1
    # A sign-changing high-degree pin and an original graph loop are both priced at their true loss.
    small = [(0,1),(1,2),(0,2),(1,1)]
    for planted in range(8):
        target = sum((((planted >> u)^(planted >> v)) & 1) << j for j,(u,v) in enumerate(small))
        for fixed in ((0,), (0,2),(1,2)):
            heavy = set(fixed)
            pins = planted & sum(1 << v for v in heavy)
            z = pinned_cut(small,target,heavy,pins,3,forest_only=False)
            assert all((z^pins) >> v & 1==0 for v in heavy)
            assert all(((z>>u)^(z>>v)^(target>>j)) & 1==0 for j,(u,v) in enumerate(small))
            assert pinned_cut(small,target^8,heavy,pins,3,forest_only=False) is None
    return len(edges),2051,1


def both_directions(high):
    rows = [(1,2,-3),(1,2,3)]
    edges = [(2,0),(2,1)]
    free_site,free_graph = 4,3
    for v in range(2):
        for _ in range(2050):
            rows.append((1,free_site,-(free_site+1)))
            free_site += 2
            u = v if high else 2
            edges.append((u,free_graph))
            free_graph += 1
    # One shared old bit puts all 2,400 disjoint triangles into the other graph coset.
    pivot = free_site
    for _ in range(2400):
        a = free_site+1
        free_site += 3
        for i,j in ((0,1),(1,2),(2,0)):
            rows.append((pivot,a+i,a+j))
            edges.append((free_graph+i,free_graph+j))
        free_graph += 3
    assert 2400>3*len(rows)/32
    assert decode_nearby_graph(rows,edges,rank_limit=0) is None
    result = decode_nearby_graph(rows,edges)
    assert (result.original_defect,result.graph_defect,result.errors)==(1,1,1)
    assert result.word[pivot]==1 and result.loss==loss(rows,result.word)
    assert result.light_flips==int(not high)
    return len(rows),result.light_flips,result.errors,result.loss


def fano_components():
    small_graphs = (
        [(0,1),(0,2),(1,2),(1,2),(0,2),(0,1),(0,0)],
        [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4)],
    )
    all_rows,all_edges = [],[]
    source_contacts = []
    name_offset = graph_offset = 0
    for component,logical in enumerate(small_graphs):
        rows,paths,_ = cycle_print(list(range(1,8)),32,7,613+component)
        if component==1:
            j = paths[1][0]
            row = list(rows[j])
            k = next(k for k in (1,2) if row[k]>0)
            row[k] = -row[k]
            rows[j] = tuple(row)
        source_contacts.append(name_offset+abs(rows[0][1]))
        all_rows.extend(tuple(v+name_offset if v>0 else v-name_offset for v in row) for row in rows)
        name_offset += max(abs(v) for r in rows for v in r)
        graph_edges = [None]*len(rows)
        new = graph_offset+5
        for labels,(u,v) in zip(paths,logical):
            vertices = [graph_offset+u,*range(new,new+len(labels)-1),graph_offset+v]
            new += len(labels)-1
            for e,ends in zip(labels,zip(vertices,vertices[1:])):
                graph_edges[e] = ends
        for e in range(len(rows)):
            if graph_edges[e] is None:
                graph_edges[e] = (graph_offset,new)
                new += 1
        all_edges.extend(graph_edges)
        graph_offset = new
    # Every connector clause has a private site, so the connector rows are coloops.
    pivot = name_offset+1
    for i in range(30):
        u = source_contacts[i] if i<2 else pivot+2*i+1
        v = pivot+2*i+2
        all_rows.append((pivot,-u,v) if i<15 else (-pivot,u,v))
        all_edges.append((0,graph_offset+i))
    return all_rows,all_edges


def named_fano_words():
    rows,edges = fano_components()
    rng = Random(4121)
    names = sorted({abs(v) for row in rows for v in row})
    renamed = names.copy()
    rng.shuffle(renamed)
    gauge = {v:w*rng.choice((-1,1)) for v,w in zip(names,renamed)}
    order = list(range(len(rows)))
    rng.shuffle(order)
    rows = [tuple(gauge[abs(v)]*(1 if v>0 else -1) for v in rows[e]) for e in order]
    edges = [edges[e] for e in order]
    assert all(len(set(map(abs,r)))==3 for r in rows)
    assert len({tuple(sorted(map(abs,r))) for r in rows})==len(rows)
    out = decode_nearby_graph(rows,edges)
    assert (out.original_defect,out.graph_defect)==(1,1)
    assert out.loss==loss(rows,out.word)<=out.errors<3*len(rows)/32
    physical = []
    for decorated in (False,True):
        printed = [r for gadget in print_native(rows,decorated)[2] for r in gadget]
        # Increasing initial path names give the same gadget order after literal inversion.
        full,got = decode_printed(printed,edges)
        assert (got.original_defect,got.graph_defect)==(1,1)
        assert loss(printed,full)==got.loss<=got.errors<3*len(rows)/32
        physical.append((len(printed),got.errors,got.loss))
    return len(rows),out.errors,out.loss,physical


if __name__=="__main__":
    print("all independent light repair right sides",light_systems())
    print("heavy-pin edges, naive loss, repaired loss",pinned_controls())
    print("both directions with heavy and light corrections",[both_directions(h) for h in (True,False)])
    print("named Fano pair and complete printed scores",named_fano_words())
