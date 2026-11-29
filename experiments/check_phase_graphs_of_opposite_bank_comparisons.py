"""Check the signed conjugacies, both endpoint distances, and the strict native cutoff."""

from fractions import Fraction as Q
from itertools import combinations
from random import Random

import networkx as nx

from check_histogram_prices_on_numbered_pivot_rows import star_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from phase_graphs_of_opposite_bank_comparisons import (
    closest_component_phases, full_pair_distance, signed_gauge, subset_transitions,
)
from scoring_pivot_words_from_comparison_histograms import comparison_count, printed_histogram_word, score_histogram


def complete_graph_control():
    graph = nx.complete_graph(5)
    sites = list(graph.edges)
    masks = [sum(1<<i for i,e in enumerate(sites) if v in e) for v in graph]
    gauge_tests = compared = closed = 0
    widths = []
    for ell in (2,3,4,5):
        vertices,edges = subset_transitions(len(sites),[(s,0) for s in masks],[ell])
        counts = [0,0]
        for label in range(32):
            bits = [(label>>i)&1 for i in range(5)]
            phase,parts,walk = signed_gauge(vertices,edges,bits)
            assert bool(walk)==(ell>=3 and label.bit_count()%2==1)
            if walk:
                assert walk[0][0]==walk[-1][1] and all(a[1]==b[0] for a,b in zip(walk,walk[1:]))
                assert all(x^y==masks[j] for x,y,j in walk) and sum(bits[j] for _,_,j in walk)%2
                closed += len(walk)
            else:
                assert all(phase[x]^phase[y]==bits[j] for x,y,j in edges)
            counts[bool(walk)] += 1
            if ell==2:
                for word in range(1<<len(sites)):
                    bad = sum((word&mask).bit_count()%2!=b for mask,b in zip(masks,bits))
                    assert closest_component_phases(edges,phase,parts,word)==Q(bad,2*len(masks))
                    compared += 1
            gauge_tests += 1
        widths.append((ell,len(vertices),len(edges),*counts))
    return widths,gauge_tests,compared,closed


def boundary_controls():
    graphs = [g for g in nx.graph_atlas_g() if len(g)>0 and set(dict(g.degree).values())=={4}]
    graphs.extend(nx.circulant_graph(n,[1,2]) for n in (8,9,10))
    measures = controls = 0
    for graph in graphs:
        sites = list(graph.edges)
        masks = [sum(1<<i for i,e in enumerate(sites) if v in e) for v in graph]
        by_size = [len(sites)]*(len(graph)+1)
        for selected in range(1,1<<len(graph)):
            total = 0
            for j,mask in enumerate(masks):
                if selected>>j&1:
                    total ^= mask
            k = selected.bit_count()
            assert total!=0 or k==len(graph)
            by_size[k] = min(by_size[k],total.bit_count())
            measures += 1
        for width in range(2,5):
            if 2*width>=max(by_size[1:]):
                continue
            signs = [1]+[0]*(len(graph)-1)
            for levels in ([width],list(range(width+1))):
                vertices,edges = subset_transitions(len(sites),zip(masks,signs),levels)
                phase,_,walk = signed_gauge(vertices,edges,signs)
                assert not walk and all(phase[x]^phase[y]==signs[j] for x,y,j in edges)
                controls += 1
    return measures,controls


def all_comparisons():
    rng = Random(240125)
    tested = 0
    for trial in range(3):
        row_sites = [3<<(2*i) for i in range(30)]
        # Raw pivot request is row sign plus the two exterior bits.
        row_phase = [rng.randrange(2) for _ in row_sites]
        signs = [row_phase[i]^row_phase[j] for i in range(15) for j in range(15,30)]
        masks = [row_sites[i]^row_sites[j] for i in range(15) for j in range(15,30)]
        vertices,edges = subset_transitions(60,zip(masks,signs),[2])
        phase,parts,walk = signed_gauge(vertices,edges,signs)
        assert not walk and len(edges)==675
        assert sorted(len(g) for g in parts if len(g)>1)==[2]*450+[30]
        for i in range(16):
            for j in range(16):
                raw_requests = [int(k<i) for k in range(15)]+[int(k>=j) for k in range(15)]
                word = sum((b^a)<<(2*k) for k,(b,a) in enumerate(zip(raw_requests,row_phase)))
                assert closest_component_phases(edges,phase,parts,word)==full_pair_distance(i,j)
                tested += 1
    return tested


def threshold():
    ratios = []
    for i in range(16):
        for j in range(i,16):
            d = full_pair_distance(i,j)
            rate = Q(comparison_count(i,j),225)
            assert rate/2<=d<=Q(451,678)*rate
            if d:
                ratios.append((Q(i,60)/d,i,j))
    best = max(t[0] for t in ratios)
    assert best==Q(585,1142)
    assert [(i,j) for q,i,j in ratios if q==best]==[(13,13)]
    assert Q(3,32)/best==Q(571,3120)
    return best,Q(3,32)/best


def scored_boundary():
    counts = [173]*90+[0]*118
    rows = []
    guide = {}
    plant = {}
    for k,count in enumerate(counts):
        p = k+1
        sites = [len(counts)+60*k+j+1 for j in range(60)]
        if k:
            sites[0] = len(counts)+60*(k-1)+59
        rows.extend(star_rows(p,sites,count,6+(k%2) if count else 0))
        guide.update(dict.fromkeys(sites,0))
        plant.update({v:j%2 for j,v in enumerate(sites)})
        plant[p] = 1
    d = (90*full_pair_distance(13,13)+118*full_pair_distance(0,15))/208
    assert d==Q(571,3120)
    assert literal_score(rows,plant)==0
    answer = score_histogram(rows,guide)
    assert answer.loss==585 and 32*answer.loss==3*len(rows)
    natives = []
    for dec in (False,True):
        flat = [r for group in print_native(rows,dec)[2] for r in group]
        received,gauge = transformed(flat,Random(349831+dec))
        local = []
        for old in (guide,{v:plant[v] for v in guide}):
            renamed = {abs(gauge[v]):bit^(gauge[v]<0) for v,bit in old.items()}
            answer = printed_histogram_word(received,renamed)
            assert literal_score(received,answer.word)==answer.loss
            local.append(answer.loss)
        assert local==[585,0]
        natives.append((len(received),*local))
    return len(rows),d,natives


if __name__ == "__main__":
    print("odd-charge subset levels, signings, exact distances and negative walks",complete_graph_control(),flush=True)
    print("cut sizes and signed conjugacies on entire allowed levels",boundary_controls(),flush=True)
    print("full lifted bank distances and sharp scalar threshold",all_comparisons(),threshold(),flush=True)
    print("literal boundary and perfect controls on both complete printers",scored_boundary(),flush=True)
