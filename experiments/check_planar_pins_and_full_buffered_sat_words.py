"""Check absolute pin probabilities, named lifts, and two printed grid families."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import log2, prod
from random import Random
from types import SimpleNamespace
from unittest.mock import patch

import networkx as nx

from amplifying_a_reversible_program_on_buffered_named_sat_fibers import native_sample
from canceling_unobserved_star_components_in_activity_polynomials import fundamental, indices
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss, preparation
from check_ordinary_buffered_fiber_on_received_sat_printers import ScriptedDraw, errors_at
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from native_words_at_the_last_sat_temperature_after_a_private_message import LastCellNativeWords
from ordinary_buffered_sat_fiber_from_received_row_errors import BufferedErrorTrellis
from planar_cold_responses_on_hidden_sixty_site_stars import PlanePairLaw, pair
from planar_ordinary_sat_reference_with_separated_pinned_components import AbsolutePlaneSpins, PlanarBufferedReference
from synthesizing_pauli_clause_updates import parity
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms


def brute_spins(law, fixed):
    vertices = tuple(law.graph)
    atoms = []
    for bits in product(range(2), repeat=len(vertices)):
        assignment = dict(zip(vertices,bits,strict=True))
        if all(assignment[v]==b for v,b in fixed.items()):
            mass = prod(t[assignment[a]^assignment[b]] for (a,b),t in law.factors.items())
            atoms.append((assignment,mass))
    return atoms


def brute_branches(spins, atoms, wanted):
    pins = spins.inside.copy()
    path = []
    probability = Fraction(1)
    for group in spins.components:
        anchors = [v for v in group if v in spins.fixed]
        root = anchors[0] if anchors else group[0]
        if not anchors:
            path.append((2,wanted[root]))
            probability /= 2
        for a,b in nx.bfs_edges(spins.law.graph,root):
            e = pair(a,b)
            bit = wanted[a]^wanted[b]
            if b not in spins.fixed and e not in pins:
                total = sum(value for _,value in atoms)
                one = sum(value for s,value in atoms if s[a]^s[b])
                probability *= Fraction(one if bit else total-one,total)
                path.append((total,0 if bit else one))
            pins[e] = bit
            atoms = [(s,value) for s,value in atoms if s[a]^s[b]==bit]
    return path,probability


def spin_controls():
    rng = Random(781409)
    split = [(u,v) for u in (0,1) for v in (2,3,4)]+[(5,2),(5,3),(6,4)]
    merged = nx.relabel_nodes(nx.Graph(split),{6:5})
    assert nx.is_isomorphic(merged,nx.complete_bipartite_graph(3,3))
    count = zeros = 0
    for edges in (split,[(0,1),(1,2),(2,0),(3,4)],[(0,1),(1,2)]):
        records = [(e,i%2) for i,e in enumerate(edges)]
        law = PlanePairLaw(edges,records,Fraction(1,4))
        if edges==split:
            sames = law.mass()+law.character_mass({5,6})
            odds = (sames//2,law.mass()-sames//2)
            direct = brute_spins(law,{})
            assert odds==tuple(sum(w for s,w in direct if s[5]^s[6]==h) for h in (0,1))
            print("split K3,3 endpoint weights",odds,flush=True)
        keys = list(law.factors)
        for _ in range(36):
            fixed = {v:rng.randrange(2) for v in law.graph if rng.randrange(3)}
            abs_law = AbsolutePlaneSpins(law,fixed)
            atoms = brute_spins(law,fixed)
            for amount in (0,1,len(keys)):
                extra = {e:rng.randrange(2) for e in rng.sample(keys,amount)}
                expected = sum(w for s,w in atoms if all(s[a]^s[b]==h for (a,b),h in extra.items()))
                assert abs_law.mass(extra)==expected
                count += 1
                zeros += expected==0
    l = 96
    path = [(0,1),(1,2)]
    rare = PlanePairLaw(path,[(e,0) for e in path for _ in range(l)],Fraction(1,4))
    clamp = AbsolutePlaneSpins(rare,{0:0,2:1})
    assert rare.mass()==2*(4**l+1)**2 and clamp.mass()==2*4**l
    assert clamp.mass({(0,1):0,(1,2):0})==0 and clamp.mass({(0,1):1})==4**l
    print("conditional masses, impossible outcomes, rare evidence below 2^-",count,zeros,2*l,flush=True)
    edges = [(3*i+j,3*i+j+1) for i in range(12) for j in (0,1)]
    islands = PlanePairLaw(edges,[(e,0) for e in edges],Fraction(1,4))
    fixed = {3*i+j:int(j==2) for i in range(12) for j in (0,2)}
    with patch.object(islands,"character_mass",wraps=islands.character_mass) as moments:
        assert AbsolutePlaneSpins(islands,fixed).mass()==8**12
        assert moments.call_count==12
    for bad in ([(7,0),(1,1),(2,0),(4,0)],
                [((1<<a)|(1<<b),0) for a,b in nx.complete_bipartite_graph(3,3).edges]):
        try:
            PlanarBufferedReference(SimpleNamespace(sites=6,pinned=0,records=bad),0,Fraction(1,4))
        except ValueError:
            pass
        else:
            raise AssertionError("a larger scope or a nonplanar input entered the planar sampler")
    print("independent two-root components, required even moments",12,moments.call_count,flush=True)


def named_atoms():
    n = rows_tested = 0
    # Allow partially pinned bundles and a completely unused name, in addition to the real center rule.
    rows = [(15,0),(28,1),(19,0),(19,1),(3,0),(96,1)]
    for pins,g in ((0,0),(13,9),(127,37),(3,2),(32,32),(159,11)):
        fiber = SimpleNamespace(sites=8,pinned=pins,records=rows)
        for weight in (Fraction(1),Fraction(1,4),Fraction(3,5)):
            obj = PlanarBufferedReference(fiber,g,weight)
            spin = obj.spins
            atoms = brute_spins(spin.law,spin.fixed)
            words = {y:weight**errors_at(rows,y).bit_count() for y in range(256) if not (y^g)&pins}
            assert obj.partition==sum(words.values())
            scripts = {}
            for desired,_ in atoms:
                key = tuple(desired[v] for v in sorted(desired))
                scripts[key] = brute_branches(spin,atoms,desired)
            lifts = 1 << (8-pins.bit_count()-len(obj.pivots))
            for y,mass in words.items():
                actual = {v:parity(block&y) for v,block in enumerate(obj.bundles)}
                if -1 in spin.law.graph:
                    actual[-1] = 0
                path,probability = scripts[tuple(actual[v] for v in sorted(actual))]
                assert obj.draw(ScriptedDraw(y,8,path))==y and probability/lifts==mass/obj.partition
                n += 1
            rows_tested += 1
    print("exact named laws and scripted atoms",rows_tested,n,flush=True)


def source_graph(side):
    # The square shares one outer edge with the split K3,3. The two pendant triangles select the buffer.
    base = nx.Graph([(u,v) for u in (0,1) for v in (2,3,4)])
    base.add_edges_from([(5,2),(5,3),(6,4),(5,7),(7,8),(8,5),(6,9),(9,10),(10,6)])
    grid = nx.grid_2d_graph(side,side)
    labels = {(0,0):0,(0,1):2}
    labels.update({v:i+11 for i,v in enumerate(v for v in grid if v not in labels)})
    square = nx.relabel_nodes(grid,labels)
    base.add_edges_from(square.edges)
    assert nx.check_planarity(base)[0]
    return base,square


def grid_print(side,repeat,decorated,seed):
    graph,grid = source_graph(side)
    heavy = {pair(a,b) for a,b in ((5,2),(2,0),(0,4),(4,6))}
    blocks = {v:list(range(30*v+1,30*v+31)) for v in graph}
    stars = []
    for j,(a,b) in enumerate(graph.edges):
        literals = [v for ab in zip(blocks[a],blocks[b],strict=True) for v in ab]
        if j%2:
            literals[0] *= -1
        for _ in range(repeat if pair(a,b) in heavy else 1):
            stars.append((len(stars),tuple(literals)))
    rows = ordinary_rows(stars)
    physical = [c for group in print_native(rows,decorated)[2] for c in group]
    printed,mapping = transformed(physical,Random(seed))
    low = [abs(mapping[blocks[v][0]]) for v in (7,9)]
    names = sorted({abs(v) for v in mapping.values()}-set(low))
    restore = {v:i+1 for i,v in enumerate(low+names)}
    numbered = [tuple(restore[abs(v)] if v>0 else -restore[-v] for v in row) for row in printed]
    native = LastCellNativeWords(numbered)
    index = {v:i for i,v in enumerate(native.sites)}
    masks = {v:sum(1<<index[restore[abs(mapping[name])]] for name in block) for v,block in blocks.items()}
    return native,masks,grid


def minimum_grid_width(rows):
    end = (1<<len(rows))-1
    ranks = [len(fundamental([rows[j] for j in indices(mask)])[0]) for mask in range(end+1)]
    opt = [0]*(end+1)
    for mask in range(1,end+1):
        cut = ranks[mask]+ranks[end^mask]-ranks[end]
        opt[mask] = max(cut,min(opt[mask^(1<<j)] for j in indices(mask)))
    return opt[-1]


def numbered(side,repeat,decorated):
    native,original,grid = grid_print(side,repeat,decorated,71734+side+int(decorated))
    rng = Random(93370+repeat+side+int(decorated))
    order = rng.sample(range(len(native.rows)),len(native.rows))
    records = native.restriction(order)
    fibers = BufferedSitePrograms(records,len(native.sites),2)
    assert fibers.centers==3 and len(fibers.changed)==4
    cold = grid_weight(COLD_CELL)
    test = PlanarBufferedReference(fibers,0,cold)
    assert set(original.values())==set(test.bundles) and test.spins.initial_components==2
    remote = set(test.spins.fixed)
    graph = test.spins.law.graph
    collapsed = nx.relabel_nodes(graph,{v:min(remote) for v in remote})
    collapsed.remove_edges_from(list(nx.selfloop_edges(collapsed)))
    assert not nx.check_planarity(collapsed)[0]
    grid_rows = [original[a]|original[b] for a,b in grid.edges]
    assert all(not (r&fibers.pinned) and any(mask==r for mask,_ in records) for r in grid_rows)
    width = minimum_grid_width(grid_rows) if side<=3 else None
    if side<=3:
        assert width==side-1
    frame = rng.getrandbits(fibers.sites)
    if repeat>1:
        counts = Counter(mask for mask,_ in records)
        targets = {r:h for r,h in records if counts[r]==repeat}
        assert len(targets)==4 and all(h==targets[r] for r,h in records if r in targets)
        if parity((original[5]|original[6])&frame)==sum(targets.values())%2:
            frame ^= original[5]&-original[5]
        clamped = PlanarBufferedReference(fibers,frame,Fraction(1,4))
        probability = Fraction(clamped.spins.mass(),clamped.spins.law.mass())
        other = len(records)-4*repeat
        assert 0<probability<=4*Fraction(1,4)**(repeat-other)
        print("numbered rare frame, printer, -log2 probability",decorated,
              round(log2(probability.denominator)-log2(probability.numerator),3),flush=True)
    obj = PlanarBufferedReference(fibers,frame,cold)
    if repeat==1:
        other = BufferedErrorTrellis(fibers,frame,cold,width_limit=18)
        assert other.partition==obj.partition
    received_frames = []
    def callback(actual,g,w,random):
        reference = PlanarBufferedReference(actual,g,w)
        drawn = reference.draw(random)
        assert not (drawn^g)&actual.pinned
        received_frames.append(g)
        return drawn
    loss,word = native_sample(native,order,0,2,preparation(3,4,True)[0],rng,reference=callback)
    assert len(received_frames)==1 and loss==literal_loss(native.printed,word,{abs(v) for c in native.printed for v in c})
    print("grid, repetition, printer, pivots, free sites, grid optimum width, native loss, actual clauses",
          side,repeat,decorated,len(records),fibers.sites-fibers.pinned.bit_count(),width,loss,len(native.printed),flush=True)


if __name__=="__main__":
    spin_controls()
    named_atoms()
    for side,repeat in ((2,1),(3,1),(2,64)):
        for decorated in (False,True):
            numbered(side,repeat,decorated)
