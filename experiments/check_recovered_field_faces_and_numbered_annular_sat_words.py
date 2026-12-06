"""Test face acquisition, all small named atoms and a direct transfer on original annular star prints."""

from fractions import Fraction
from itertools import combinations
from math import isqrt, log2
from random import Random
from types import SimpleNamespace

import networkx as nx

from amplifying_a_reversible_program_on_buffered_named_sat_fibers import native_sample
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss, preparation
from check_ordinary_buffered_fiber_on_received_sat_printers import ScriptedDraw, errors_at
from check_planar_pins_and_full_buffered_sat_words import brute_branches, brute_spins
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from planar_independent_sets_in_named_buffered_sat_reference_words import numbered_pair_stars
from recovering_field_faces_for_the_named_planar_sat_reference import FaceBufferedReference, minimum_field_cover, plane_faces
from synthesizing_pauli_clause_updates import parity
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms, binomial_imbalance_cap


def cover_controls():
    rng = Random(875521)
    cases = 0
    for graph in (nx.path_graph(7),nx.complete_bipartite_graph(2,7),nx.cubical_graph(),
                  nx.octahedral_graph(),nx.dodecahedral_graph(),nx.grid_2d_graph(3,4)):
        faces = plane_faces(graph)
        sites = list(graph)
        for _ in range(40):
            demand = set(rng.sample(sites,rng.randrange(len(sites)+1)))
            brute = next(k for k in range(len(faces)+1) if any(demand<=frozenset().union(*menu)
                         for menu in combinations(faces,k)))
            chosen = minimum_field_cover(faces,demand)
            assert len(chosen)==brute and demand<=frozenset().union(*(faces[i] for i in chosen))
            if brute:
                try:
                    minimum_field_cover(faces,demand,limit=brute-1)
                except ValueError:
                    pass
                else:
                    raise AssertionError("an insufficient cover budget returned a face list")
            cases += 1
    print("minimum covers versus exhaustive face lists",cases,flush=True)


def named_controls():
    rng = Random(78175)
    n = 0
    # An opposite-sign pair at a three-group scope cancels even when none of its sites is pinned.
    rows = [(7,0),(7,1),(3,0),(3,1),(3,1),(6,1),(8,0),(20,0),(20,1),(96,1)]
    for fixed in (0,3,37,127,143):
        frame = rng.randrange(256)
        obj = SimpleNamespace(sites=8,pinned=fixed,records=rows)
        for weight in (Fraction(1),Fraction(2,3)):
            ref = FaceBufferedReference(obj,frame,weight)
            atoms = brute_spins(ref.spins.law,ref.spins.fixed)
            words = {x:weight**errors_at(rows,x).bit_count() for x in range(256) if not (x^frame)&fixed}
            assert ref.partition==sum(words.values())
            lifts = 1<<(8-fixed.bit_count()-len(ref.pivots))
            for y,true_mass in words.items():
                wanted = {v:(0 if v<0 else parity(ref.bundles[v]&y)) for v in ref.spins.law.graph}
                path,q = brute_branches(ref.spins,atoms,wanted)
                assert ref.draw(ScriptedDraw(y,8,path))==y and q/lifts==true_mass/ref.partition
                n += 1
    obj = SimpleNamespace(sites=3,pinned=0,records=[(7,0),(1,0),(2,1),(4,0)])
    try:
        FaceBufferedReference(obj,0,Fraction(1,3))
    except ValueError:
        pass
    else:
        raise AssertionError("a surviving ternary interaction was treated as a pair")
    print("exact scripted signed named atoms after pin substitution and cancellation",n,flush=True)


def annulus(h,t,repeat,decorated):
    num = lambda i,j:i*t+j%t
    boundary = [num(i,j) for i in (0,h-1) for j in range(t)]
    factors = []
    for i in range(h):
        for j in range(t):
            v = num(i,j)
            factors.append((v,num(i,j+1),(i+j)%2,1))
            if i+1<h:
                factors.append((v,num(i+1,j),i%2,repeat if j==0 else 1))
    # Repeated and opposing clauses at real scopes, both between free sites and at a field.
    factors.extend(((num(1,0),num(1,1),0,1),(num(1,0),num(1,1),1,1)))
    centers = []
    for j,v in enumerate(boundary):
        p,c,d = h*t+3*j,h*t+3*j+1,h*t+3*j+2
        factors.extend(((v,p,j%2,repeat if j%t==0 else 1),(c,p,0,1),(c,d,1,1),(p,d,0,1)))
        if j==1:
            factors.extend(((v,p,0,1),(v,p,1,1)))
        centers.append(c)
    native,masks = numbered_pair_stars(factors,h*t+6*t,centers,decorated,75600+31*h+t+int(decorated))
    return native,masks


def row_transfer(fiber,frame,w,masks,h,t):
    # Independent ring-to-ring transfer of the actual signed physical row restrictions.
    within = [[] for _ in range(h)]
    across = [[] for _ in range(h-1)]
    scalar = 0
    for r,sign in fiber.records:
        nodes = [v for v,block in enumerate(masks[:h*t]) if block&r]
        sign ^= parity(frame&fiber.pinned&r)
        if not nodes:
            scalar += sign
            continue
        first,last = nodes[0]//t,nodes[-1]//t
        mask = sum(1<<(v-first*t) for v in nodes)
        if first==last:
            within[first].append((mask,sign))
        else:
            assert last==first+1
            across[first].append((mask,sign))
    def weights(rows, bits):
        return [w**sum(parity(mask&x)^sign for mask,sign in rows) for x in range(1<<bits)]
    state = weights(within[0],t)
    for layer in range(1,h):
        cross = weights(across[layer-1],2*t)
        local = weights(within[layer],t)
        state = [mass*sum(old*cross[a|(b<<t)] for a,old in enumerate(state)) for b,mass in enumerate(local)]
    return (1<<(29*h*t))*w**scalar*sum(state)


def numbered(h,t,repeat,decorated):
    native,masks = annulus(h,t,repeat,decorated)
    rng = Random(332866+repeat+t+int(decorated))
    order = rng.sample(range(len(native.rows)),len(native.rows))
    fiber = BufferedSitePrograms(native.restriction(order),len(native.sites),2*t)
    assert fiber.centers==(1<<(2*t))-1 and len(fiber.changed)==4*t and fiber.pinned==sum(masks[h*t:])
    w = grid_weight(COLD_CELL)
    g = rng.getrandbits(fiber.sites)
    ref = FaceBufferedReference(fiber,g,w,face_limit=2)
    assert [len(fs) for fs in ref.covers]==[2]
    assert ref.partition==row_transfer(fiber,g,w,masks,h,t)
    ghost1,ghost2 = sorted(ref.spins.fixed)
    merged = nx.relabel_nodes(ref.spins.law.graph,{ghost2:ghost1})
    assert not nx.check_planarity(merged)[0]
    if repeat>1:
        # Reverse all boundary fields on one rim while preserving every signed interaction.
        flip = sum(mask&-mask for mask in masks[h*t:h*t+3*t:3])
        probabilities = []
        for frame in (g,g^flip):
            result = FaceBufferedReference(fiber,frame,Fraction(1,4))
            probabilities.append(Fraction(2*result.spins.mass(),result.spins.law.mass()))
        rare = min(probabilities)
        rest = len(fiber.records)-(h+1)*repeat
        assert sum(probabilities)==1 and 0<rare<=(h+1)*Fraction(1,4)**(repeat-rest)
        print("two ghost alignments, printer, -log2 minority",decorated,
              round(log2(rare.denominator)-log2(rare.numerator),3),flush=True)
    actual = []
    def reference(observed,frame,weight,random):
        model = FaceBufferedReference(observed,frame,weight,face_limit=2)
        actual.append(tuple(len(fs) for fs in model.covers))
        return model.draw(random)
    scores = []
    tolerances = (0,Fraction(1,8)) if repeat==1 else (0,)
    names = {abs(v) for c in native.printed for v in c}
    for epsilon in tolerances:
        loss,full = native_sample(native,order,0,2*t,preparation(3,4,True)[0],rng,
                                  reference=reference,epsilon=epsilon)
        assert loss==literal_loss(native.printed,full,names)
        scores.append(loss)
    assert actual==[(2,)]*len(tolerances)
    print("height, circumference, repeats, printer, separate buffers, faces, pivots, free sites, losses, literal clauses",
          h,t,repeat,decorated,2*t,2,len(native.rows),30*h*t,scores,len(native.printed),flush=True)


if __name__=="__main__":
    cover_controls()
    named_controls()
    caps = [binomial_imbalance_cap(4*t,Fraction(1,8)) for t in (16,64,144,256,1024)]
    assert all(cap<=5*isqrt(t) for t,cap in zip((16,64,144,256,1024),caps,strict=True))
    print("original one-eighth TV cutoff at five growing annulus widths",caps,flush=True)
    for h,t,repeat in ((3,4,1),(4,5,1),(3,4,96)):
        for decorated in (False,True):
            numbered(h,t,repeat,decorated)
