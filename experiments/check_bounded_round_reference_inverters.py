"""Identify reference inverters with bounded paths between actual gate occurrences."""

from collections import defaultdict
from random import Random

from check_counting_logic_through_reference_hubs import reverse_colors, source_pair
from check_individualizing_prime_power_reference_hubs import graph_fixture
from counting_logic_through_reference_hubs import literal_template_scores
from native_reprint_of_robust_matching_losses import raw_parity_rows
from recover_old_clauses_from_robust_reprints import decode_scopes
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift, colored_links
from word_maps_for_anonymous_robust_reprints import actual_hubs


def ball(graph,roots,steps):
    reached = set(roots)
    frontier = reached
    for _ in range(steps):
        new = {y for x in frontier for y in graph[x]}-reached
        if not new:
            break
        reached.update(new)
        frontier = new
    return reached


def local_marks(clean,module_at,gate_at):
    # These are single-hub and six-module relations, before logical-wire connectivity.
    clusters = actual_hubs(clean)
    hub_of, touching, at = {},defaultdict(list),{}
    for h,pairs in enumerate(clusters):
        sites = {v for pair in pairs for v in pair}
        for v in sites:
            if len(clean[v])==96:
                touching[v].append(h)
            if len(clean[v])==64:
                hub_of[module_at[v]] = h
                at[h] = module_at[v]
    graph = {h:set() for h in range(len(clusters))}
    for hs in touching.values():
        a,b = hs
        graph[a].add(b)
        graph[b].add(a)
    gates = defaultdict(list)
    for m,g in gate_at.items():
        gates[g].append(m)
    final_ref, inverters = set(),set()
    for mods in gates.values():
        pattern = []
        for m in mods:
            near = ball(graph,[hub_of[m]],20)
            population = sum(hub_of[k] in near for k in mods)
            pattern.append(population)
            if population==4:
                final_ref.add(hub_of[m])
        if pattern==[2]*6:
            inverters.update(mods)
        assert sorted(pattern) in ([2]*6,[1,1,2,2,2,2],[1,1,4,4,4,4])
    near_final = ball(graph,final_ref,44)
    eligible = {h for h in near_final if len(graph[h])==4}
    marked = [m for h,m in at.items() if h in eligible and m in inverters]
    return near_final,hub_of,marked


def physical(rhs,aligned,seed):
    old = source_pair(rhs,aligned)
    lift = RobustMatchingLift(old,13,reference_links=reverse_colors if seed%2 else colored_links)
    permutation = list(range(1,2*lift.fibers+1))
    Random(seed).shuffle(permutation)
    scopes = {tuple(sorted(permutation[v-1] for v in sites)) for sites,_ in raw_parity_rows(lift)}
    _,geo = decode_scopes(scopes,76*len(scopes),19,retain_geometry=True)
    reached,hub_of,marked = local_marks(geo.clean_neighbors,geo.module_at,geo.gate_at)
    assert all((h in reached)==(geo.wire_at[m]==geo.reference) for m,h in hub_of.items())
    assert len(marked)==literal_template_scores(rhs,aligned)[2]
    return len(scopes),len(hub_of),len(marked)


def grid_steps():
    checked = 0
    for q in (2,3,4,7,17,32,64,105,143,210):
        graph = graph_fixture(q,list(range(q*q)))
        for i in range(q*q-1):
            x,y = divmod(i,q)
            # A positive unit move is a +2t+1 shear followed by a -2t shear.
            walk = [q*x+y, q*x+(y+2*x+1)%q, q*x+(y+1)%q]
            if y==q-1:
                walk.append(q*((x+1)%q))
            assert walk[-1]==i+1
            assert all(a==b or b in graph[a] for a,b in zip(walk,walk[1:]))
            checked += 1
    return checked


if __name__=='__main__':
    print('Actual consecutive occurrence-grid paths',grid_steps(),flush=True)
    for args in (((0,),False,91),((1,),False,212),((1,),True,497),((0,1),False,368)):
        print('Raw triples, locally typed modules and marked reference inverters',physical(*args),flush=True)
