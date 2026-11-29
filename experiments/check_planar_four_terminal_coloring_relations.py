"""Certify every synthesized disk on its physical vertices and test phase loss on odd cycles."""

from collections import Counter
from fractions import Fraction
from itertools import product

import networkx as nx
import z3

from check_four_terminals_for_pinned_plane_matchings import IndependentColoring, check_word
from four_terminals_for_pinned_plane_matchings import FourPole, edge
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from planar_four_terminal_coloring_relations import (
    ACTIVE, CROSSED, WORDS, active_swap, build, matrix, move, occupancy, permitted_relations,
    phase_complete_crossings, primitives, synthesize, words_of)
from regular_completions_on_half_clique_permissions import (
    color_from_half_set, factor_cycles, half_set_from_color, normalized)


def active_identity(counts):
    a,b,c,d = (counts.get(w,0) for w in ACTIVE)
    assert a+c==b+d
    assert all(counts[w]==counts.get(active_swap(w),0) for w in counts)
    if a+c==0:
        return 0
    total = sum(v for w,v in counts.items() if 2 not in w)
    ideal = {w for w in CROSSED if 2 not in w}
    active = [w for w in WORDS if 2 not in w]
    tv = sum(abs(Fraction(int(w in ideal),4)-Fraction(counts.get(w,0),total)) for w in active)/2
    assert tv==Fraction(1,2)
    return 1


def all_layouts():
    programs = synthesize()
    assert len(WORDS)==21 and len(programs)==1280 and len(set(map(occupancy,programs)))==256
    assert set(programs)==set(permitted_relations())
    representatives,counts = {},{}
    prim = primitives()
    seed_count = 0
    for p in prim.values():
        for allowed in range(1<<len(p.edges)):
            active_identity(p.table(allowed))
            seed_count += 1
    # Numerical coefficients are propagated over nonnegative integers. The SAT
    # comparison below checks the actual physical graph for every output table.
    checked = witnessed = active_tables = 0
    for relation,node in sorted(programs.items(),key=lambda kv:kv[1].size):
        disk = build(relation,programs)
        assert set(disk.graph)==set(range(node.size)) and len(set(disk.ports))==4
        augmented = disk.graph.copy()
        cap = list(range(node.size,node.size+4))
        augmented.add_edges_from(zip(cap,disk.ports))
        augmented.add_edges_from(zip(cap,cap[1:]+cap[:1]))
        augmented.add_edges_from((v,node.size+4) for v in cap)
        assert nx.is_connected(augmented) and nx.check_planarity(augmented)[0]
        if node.primitive:
            tab = prim[node.primitive].table(node.allowed)
        else:
            tab = Counter()
            for l,n in counts[node.left].items():
                for r,m in counts[node.right].items():
                    if (l[3],l[2])==r[:2]:
                        tab[l[0],l[1],r[2],r[3]] += n*m
        tab = {move(w,node.symmetry):v for w,v in tab.items()}
        counts[relation] = tab
        assert matrix(tab)==relation
        active_tables += active_identity(tab)
        solver = IndependentColoring(disk.graph,disk.pins,disk.ports)
        legs = solver.keys[len(solver.edges):]
        for boundary in product(range(3),repeat=4):
            status = solver.solver.check(*(row[c] for row,c in zip(legs,boundary)))
            assert status==(z3.sat if boundary in tab else z3.unsat)
            checked += 1
            if status==z3.sat:
                witnessed += 1
                if relation not in representatives:
                    w = solver.colors()
                    word = dict(zip(solver.edges,w[:len(solver.edges)]))
                    assert w[-4:]==boundary
                    check_word(disk.graph,disk.ports,disk.pins,boundary,word)
                    representatives[relation] = boundary
    assert len(representatives)==1279 and checked==103680
    crossing = [r for r in programs if occupancy(r)=={0,5,10,15}]
    assert len(crossing)==9 and len(phase_complete_crossings())==3
    for r in crossing:
        d = build(r)
        independent = IndependentColoring(d.graph,d.pins,d.ports).all_boundaries()
        assert independent==counts[r]
    print("seed pin lists",seed_count,"physical support decisions",checked,"SAT",witnessed,
          "feasible representatives",len(representatives),"nonempty active laws",active_tables)
    print("smallest constructed sizes",sorted(Counter(n.size for n in programs.values()).items()))
    print("all crossed supports",len(crossing),"with all nine named transmissions",len(phase_complete_crossings()))
    return counts


def two_crossings(disk,tab,leak):
    """Introduce two crossings between opposite rim edges in one face of the triangular prism."""
    n = len(disk.graph)
    first_base,second_base = 6,6+n
    graph = nx.circular_ladder_graph(3)
    graph.remove_edges_from(((0,1),(3,4)))
    pins = {(0,2),(1,2),(3,5),(4,5)}
    u,v,w,x = leak
    assert (w,x)==(1-u,1-v)
    colors = {(0,2):1-u,(1,2):1-w,(3,5):1-v,(4,5):1-x,(0,3):2,(1,4):2,(2,5):2}
    stages = ((first_base,leak),(second_base,(x,w,x,w)))
    for offset,boundary in stages:
        graph.add_edges_from((offset+a,offset+b) for a,b in disk.graph.edges)
        pins.update((offset+a,offset+b) for a,b in disk.pins)
        interior = tab[boundary]
        colors.update({(offset+a,offset+b):c for (a,b),c in interior.items()})
    p = tuple(first_base+i for i in disk.ports)
    q = tuple(second_base+i for i in disk.ports)
    links = {(0,p[0]):u,(3,p[1]):v,(p[2],q[1]):w,(p[3],q[0]):x,(1,q[3]):w,(4,q[2]):x}
    graph.add_edges_from(links)
    colors.update(links)
    pins.update(links)
    return graph,pins,colors


def crossing_control(counts):
    original = nx.circular_ladder_graph(3)
    base_pins = normalized((v,v//3*3+(v+1)%3) for v in original)
    assert sorted(map(len,factor_cycles(6,base_pins)))==[3,3]
    assert IndependentColoring(original,base_pins).solver.check()==z3.unsat
    totals = Counter()
    for r in phase_complete_crossings():
        d = build(r)
        p = FourPole(d.graph,d.ports)
        permit = p.selector(d.pins)
        templates = {}
        for marked,rows in p.rows.items():
            if not marked&~permit:
                for boundary,inner in rows:
                    templates[boundary] = dict(zip(p.edges,inner,strict=True))
        assert set(templates)==words_of(r)
        leaks = sorted(set(templates)-CROSSED)
        assert len(leaks) in (2,4)
        for leak in leaks:
            g,pins,word = two_crossings(d,templates,leak)
            assert nx.check_planarity(g)[0] and nx.is_connected(g) and set(dict(g.degree()).values())=={3}
            assert all(word[e]!=2 for e in pins)
            factor,half = half_set_from_color(g,word)
            assert pins<=factor and color_from_half_set(g,factor,half)==word
            assert IndependentColoring(g,pins).solver.check()==z3.sat
            full,rows,loss = packed_native_word(len(g),half,factor)
            assert loss==0
            totals["words"] += 1
            totals["bits"] += full.sites
            totals["rows"] += rows
        a,b,c,dv = (counts[r].get(w,0) for w in ACTIVE)
        relative_cost = Fraction((a+c)**2,2*a*c)
        if len(leaks)==2:
            assert relative_cost==2
        print("named-complete cross",len(d.graph),len(d.pins),len(leaks),[a,b,c,dv],
              "uniform ideal second moment",relative_cost)
    print("two-crossing planarizations of the failing prism",dict(totals))


def prescribed_inputs():
    # The two layouts have complementary spurious active orbits. Reweight a
    # single allowed internal matching by positive product edge activities.
    modes = []
    for relation in phase_complete_crossings():
        disk = build(relation)
        supported = words_of(relation)
        if len(supported-CROSSED)!=2:
            continue
        piece = FourPole(disk.graph,disk.ports)
        allowed = piece.selector(disk.pins)
        preferred = ACTIVE[0] if ACTIVE[1] in supported else ACTIVE[2]
        favorite = next(m for m,rows in piece.rows.items() if not m&~allowed
                        and any(w==preferred for w,_ in rows))
        modes.append((piece,allowed,favorite))
    for k in (1,2,4,16,64):
        average = [Fraction(),Fraction()]
        for piece,allowed,favorite in modes:
            counts = Counter()
            for m,rows in piece.rows.items():
                if not m&~allowed:
                    coeff = Fraction(1,k**((m&~favorite).bit_count()))
                    for boundary,_ in rows:
                        counts[boundary] += coeff
            active_identity(counts)
            a,b,c,d = (counts[w] for w in ACTIVE)
            rates = (a/(a+b),c/(c+d))
            assert min(rates)<=Fraction(1,2) and max(rates)==1
            for i in range(2):
                average[i] += rates[i]/2
        expected = Fraction(3*k*k+1,4*k*k+2)
        assert average==[expected,expected] and expected<Fraction(3,4)
        print("independently normalized input channels",k,*average)


if __name__=="__main__":
    crossing_control(all_layouts())
    prescribed_inputs()
