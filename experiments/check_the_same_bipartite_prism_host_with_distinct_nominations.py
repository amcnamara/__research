"""Grant the old matching sampler on exactly the same simple graph with all distinct tags."""
from fractions import Fraction
from random import Random

import networkx as nx

from a_three_way_copy_in_simple_bipartite_prism_exchanges import (
    MixedGuard,E,Network,Split,bitset,probe,selected,split)
from exchanged_latin_blocks_at_the_prism_marker import ordered_program
from rotation_covers_for_exchanged_latin_prism_colors import RotationCover
from seeded_exact_one_ports import solutions


def regular(net):
    g = net.graph()
    chosen = nx.bipartite.maximum_matching(g)
    assert len(chosen)==len(g)
    active = [0]*len(g)
    for (i,a),(j,b) in net.links:
        if chosen[i]==j:
            active[i] = 1<<a
            active[j] = 1<<b
    blank = Network((E,)*len(g),net.links,())
    triples,labels = blank.emit(active)
    marker = 1
    cover = RotationCover(triples,marker)
    assert not cover.branch and all(cover.parts)
    for sector in cover.parts:
        assert len(sector)==1
    assert cover.overlap(selected(labels,active),0)
    return cover,labels,active


def check():
    rng = Random(36124)
    net = probe(True)
    c,l,d = regular(net)
    counts = c.counts(c.counter(rng,Fraction(1,100)))
    assert all(counts)
    choices = split(c.triples,l,d)
    for b in range(2):
        word = c.sample(rng,bit=b)
        assert c.overlap(word,b)==1
        assert (choices.lift(bitset(word))>>3&1)==b
    print("distinct on 24",counts)
    m = MixedGuard(1,((1,-1),),1)
    cover,l,d = regular(m.network)
    assert len(cover.cells)==1296
    # Read the marker at its copy's first E cell, where its complement and
    # true signal are the first two rotations and the third one is impossible.
    cell = m.m+15*m.marker
    first = m.modes({i for i in range(m.m) if m.source.program.default>>i&1})
    default = selected(m.labels,first)
    out = ordered_program(m.triples,9*cell+1,default)
    alt = Split(out.rows,inverted=True,by_color=True)
    assert alt.program.successor==out.program.successor
    assert (alt.program.default==out.program.default==m.physical.program.default
            and out.program.default==split(cover.triples,l,d).program.default)
    total = [0,0]
    for a in solutions(m.rows):
        ids = selected(m.labels,m.modes(a))
        expected = int(m.marker in a)
        assert int(out.rows[0][1]-1 in ids)==expected==int(out.rows[0][0]-1 not in ids)
        assert out.rows[0][2]-1 not in ids
        total[expected]+=1
    assert total==[1,4]
    print("distinct on guard host, retained",len(cover.cells),"matched sectors",len(cover.parts))
    print("paired marker row, both phases",out.rows[0],total)


if __name__=="__main__":
    check()
