"""Exhaust the signed 13-row color block and test literal private repairs at fixed rare gauges."""

from itertools import combinations, product
from random import Random

import networkx as nx

from check_positive_probes_and_cyclic_ports_on_the_original_sat_verifier import cyclic_rows
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import complete_native
from check_three_shore_kernel_words_on_the_original_sat_print import triangle_host
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from compact_sat_words_from_three_row_cores import ThreeRowSource
from rainbow_matchings_in_the_compact_sat_source import buckets, printed_rows


def signed_colors():
    # Coordinate 2i and 2i+1 are the two majority bits in core i.
    # Gauges put their own doubled occurrence in the positive orientation.
    forbidden = list(combinations(range(8),3))
    fibers = []
    for i in range(3):
        fibers.append([tuple(sum(1 << w for w in range(64)
                                 if (r+2*((w >> (2*i)) & 3)) not in holes)
                             for r in (0,1)) for holes in forbidden])
    canonical = forbidden.index((3,5,7))
    hits = []
    for signs in range(64):
        allowed = 0
        for w in range(64):
            a = [(w >> (2*i)) & 1 for i in range(3)]
            b = [(w >> (2*i+1)) & 1 for i in range(3)]
            if all(a[i] or b[i] or (a[(i+1)%3] ^ ((signs >> i)&1)) for i in range(3)):
                if any(b[i] ^ ((signs >> (i+3)) & 1) for i in range(3)):
                    allowed |= 1 << w
        for i,(a0,a1) in enumerate(fibers[0]):
            for j,(b0,b1) in enumerate(fibers[1]):
                p,q,s,t = (allowed & a & b for a,b in ((a1,b1),(a1,b0),(a0,b1),(a0,b0)))
                for h,(c0,c1) in enumerate(fibers[2]):
                    if (p & (c0|c1)) or ((q|s) & c1):
                        continue
                    assert t & c0 and t & c1 and s & c0 and q & c0
                    hits.append((signs,i,j,h))
    assert hits==[(s,canonical,canonical,canonical) for s in range(0,64,8)]
    print("three distinct corners per core, after six gauges",64*len(forbidden)**3,"eight canonical cases")


def private_choices(graph):
    q,triples,roles = cyclic_rows(graph)
    rows = list(printed_rows(q,triples))
    matching = {tuple(sorted(edge)) for edge in nx.max_weight_matching(graph,maxcardinality=True)}
    selected = {e for e,edge in enumerate(roles) if edge in matching}
    assert len(selected)==q
    addresses = {frozenset(map(abs,row)):i for i,row in enumerate(rows)}
    word = {3*e+1+j:int((e in selected)==(j==0)) for e in range(3*q) for j in range(3)}
    changes = []
    for z,group in buckets(triples,range(3*q),2).items():
        target = next(e for e in group if e%27//9==z%3)
        idx = addresses[frozenset(3*e+3 for e in group)]
        rows[idx] = tuple(v if v==3*target+3 else -v for v in rows[idx])
        if target in selected:
            changes.append(3*next(e for e in group if e!=target)+3)
    raw,naming = transformed(rows,Random(44))
    def numbered():
        return {abs(naming[v]):bit ^ (naming[v]<0) for v,bit in word.items()}
    old = numbered()
    for v in changes:
        word[v] = 0
    fixed = numbered()
    flow = ThreeRowSource(raw).robust_word().word
    scores = [literal_score(raw,w) for w in (old,fixed,flow)]
    assert scores[:2]==[3*len(graph),0]
    for decor in (False,True):
        assert [complete_native(raw,w,decor)[2] for w in (old,fixed,flow)]==scores
    print("received rows, restored template / private fit / original flow",len(graph),len(raw),scores)


if __name__=="__main__":
    signed_colors()
    private_choices(nx.complete_graph(4))
    private_choices(triangle_host(nx.complete_graph(4))[0])
