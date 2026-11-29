"""Replay finite source losses, complete weighted views, boundary messages, and cycle switches."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from local_terms_on_guarded_matching_covers import (
    LocalGuardLaw, MacroCover, cover_offsets, incidence_cover, loss_histogram, opposed_literal_word,
    source_clauses)


def term_controls():
    graphs = []
    for planted, opt, minimizers in ((True,0,8),(False,15,6)):
        cover = incidence_cover(8,2,planted)
        rows = source_clauses(cover)
        h = loss_histogram(rows,6)
        assert len(rows) == 128 and min(h) == opt and h[opt] == minimizers and sum(h.values()) == 64
        witness = opposed_literal_word(rows,6)
        assert (witness is not None) == planted
        if planted:
            assert all(any((witness >> (abs(v)-1) & 1) == (v > 0) for v in row) for row in rows)
        assert len(MacroCover(cover).ball((0,),None,old_only=True)) == 134
        law = LocalGuardLaw(rows,6)
        assert Counter(c[0] for c in law.colors.values()) == {2:1548,3:2194}
        assert len(law.pairs) == 4644 and len(law.guards) == 128
        assert Counter(law.coefficients.values()) == {1:3992,32:780}
        assert sum(law.coefficients.values()) == 28952
        graphs.append(law)
    for r,types in enumerate((40,65,124,182,273,354,448,537)):
        left,right = (graph.histograms(r) for graph in graphs)
        assert len(left[0]) == len(right[0]) == types
        delta = tuple(sum((p-q).values()) for p,q in zip(left,right,strict=True))
        assert delta == ((0,0) if r < 7 else (24,86))
    print("two connected 128-row covers, optima 0 and 15; 4772 native terms each, L=28952;",
          "equal views through radius 6, radius 7 weighted TV 86/28952")
    return graphs


def brute_tree(law, root, inside, pins, beta):
    sites = sorted(inside)
    contacts = [c for c in law.pairs.values() if c.binary in inside or c.packet in inside]
    normalizer = bad = assignments = 0
    max_cost = len(law.guards & inside) + sum(c.weight for c in contacts)
    for values in product(*(range(law.colors[v][0]) for v in sites)):
        word = dict(pins)
        word.update(zip(sites,values,strict=True))
        cost = sum(word[v] == 0 for v in law.guards & inside)
        for c in contacts:
            local = c.sign ^ int(word[c.packet] == c.position)
            cost += c.weight * int(local != word[c.binary])
        w = 1 << (beta * (max_cost-cost))
        normalizer += w
        if len(root) == 1:
            defect = word[root[0]] == 0
        else:
            c = law.pairs[root]
            defect = (word[c.binary] ^ c.sign) != (word[c.packet] == c.position)
        bad += w * defect
        assignments += 1
    return Fraction(bad,normalizer),assignments


def pinned_controls(graphs):
    comparisons = configurations = 0
    rng = Random(81823)
    for law in graphs:
        for beta in (1,256):
            for i in range(18):
                root = (rng.choice(sorted(law.guards)),) if i%3 == 0 else rng.choice(tuple(law.pairs))
                inside = set(root)
                while len(inside) < 2+i%5:
                    candidates = [v for v in sorted(law.boundary(inside))
                                  if sum(u in inside for *_,u in law.adjacency[v]) == 1]
                    inside.add(rng.choice(candidates))
                pins = {v:rng.randrange(law.colors[v][0]) for v in sorted(law.boundary(inside))}
                expected,n = brute_tree(law,root,inside,pins,beta)
                assert law.tree_marginal(root,inside,pins,beta) == expected
                comparisons += 1
                configurations += n
        guard = min(law.guards)
        for preferred in (0,1):
            pins = {}
            for *_,packet in law.adjacency[guard]:
                c = law.pairs[guard,packet]
                assert c.weight == 1
                pins[packet] = next(b for b in range(3) if c.mismatch(preferred,b) == 0)
            marginal = law.tree_marginal((guard,),{guard},pins)
            expected = Fraction(1 << 512,1 + (1 << 512)) if preferred == 0 else Fraction(1,1 + (1 << 1024))
            assert marginal == expected
            comparisons += 1
    print(comparisons,"exact boundary-message comparisons,",configurations,"interior words")


def switch_controls():
    total_cycles = total_joins = 0
    for planted in (False,True):
        for split in (False,True):
            sheets = 64 if not split else 32
            cover = incidence_cover(1,sheets,planted,Random(2704))
            if split:
                for j,row in enumerate(cover):
                    for i,p in enumerate(row):
                        d = cover_offsets(j,planted)[i]
                        p[:] = [t ^ d for t in range(sheets)]
            old = source_clauses(cover)
            graph = MacroCover(cover)
            g = 2 if split else 3
            cycles,joins = graph.repair(g,planted)
            rebuilt = MacroCover(cover)
            assert rebuilt.edges == graph.edges
            for u in range(graph.hub+1):
                assert set(rebuilt.adjacency[u]) == set(graph.adjacency[u])
            assert len(graph.ball((0,),None,old_only=True)) == graph.hub
            assert not graph.short_old_edges(g)
            rows = source_clauses(cover)
            assert sum(a != b for a,b in zip(rows,old,strict=True)) <= 2*(cycles+joins)
            for j,row in enumerate(cover):
                for i,p in enumerate(row):
                    assert sorted(p) == list(range(sheets))
                    if planted:
                        assert all((v ^ t) % 2 == cover_offsets(j,True)[i] for t,v in enumerate(p))
            if planted:
                assert all(any(((abs(v)-1) % sheets) % 2 == (v > 0) for v in row) for row in rows)
                assert opposed_literal_word(rows,3*sheets) is not None
            total_cycles += cycles
            total_joins += joins
    assert total_cycles and total_joins
    print(total_cycles,"short-cycle switches and",total_joins,"old component joins")


if __name__ == "__main__":
    graphs = term_controls()
    pinned_controls(graphs)
    switch_controls()
