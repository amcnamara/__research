"""Put a single opposition triangle into both genuine banks of a signed degree-five SAT source."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, product
from random import Random

from charged_quartet_cuts_on_expanding_sat_sources import transversal_triples
from connected_five_clause_folded_sat_fixture import numbered_rows
from shared_right_masks_on_the_degree_five_sat_expander import shared_mask_inventory


@dataclass
class TriangleInput:
    rows: tuple
    signed_old: tuple
    links: tuple
    placements: tuple
    triangle: tuple
    truth_checks: int
    primary_slots: tuple


def switched_triangle_source(seed, *, one_clique=False, sheets=1, copies=2, trap_rounds=4,
                             old_signs=None, bank_choices=None):
    if min(sheets,copies,trap_rounds)<1:
        raise ValueError("expected positive sheet, copy, and frame counts")
    old = tuple(tuple(15*((s+1)%sheets if c==j==0 else s)+v
                      for j,v in enumerate(scope))
                for s in range(sheets) for c,scope in enumerate(transversal_triples()))
    colors = tuple((i+2*j)%5 for i in range(5) for j in range(5))*sheets
    incident = defaultdict(list)
    for c,scope in enumerate(old):
        for v in scope:
            incident[v].append(c)
    groups = [incident[min(incident)]] if one_clique else incident.values()
    links = tuple(sorted(edge for group in groups for edge in combinations(group,2)))

    rng = Random(seed)
    switched = [rng.randrange(2) for _ in old] if old_signs is None else tuple(old_signs)
    if len(switched)!=len(old) or any(v not in (0,1) for v in switched):
        raise ValueError("expected one old clause switch per scope")
    if bank_choices is not None:
        bank_choices = tuple(bank_choices)
        if len(bank_choices)!=3*trap_rounds or any(v not in (0,1) for v in bank_choices):
            raise ValueError("expected one bank choice for each distinguished triangle edge")
    negative = sorted(c for edge in links for c in edge if switched[c])
    if not negative or all(switched):
        raise ValueError("the selected signs need an active negative and a frozen positive clause")
    trap_chart = negative[0]
    signed_old = tuple(tuple((-1 if bit else 1)*(v+1) for v in scope)
                       for bit,scope in zip(switched,old,strict=True))

    # The primary left question only reads frozen bits. In a switched moving
    # clause the seven labels in order are 0..6 instead of 1..7. The same
    # Boolean masks, indexed by order, have the same forced differences.
    inventory, gauge_at_top, count = shared_mask_inventory(
        seed,one_clique=one_clique,traps=False,rows=old,colors=colors)
    assert count == len(links)
    primary_slots = {}
    for link_index, link in enumerate(links):
        terms = inventory[2*link_index][0]
        for side,chart in enumerate(link):
            block = terms[30*side:30*(side+1)]
            slots = tuple((abs(a),abs(b),(a<0)^(b<0)) for a,b in zip(block[::2],block[1::2]))
            assert primary_slots.setdefault(chart,slots) == slots

    right = tuple(product(range(7),range(1,8),range(1,8),range(1,8)))
    domain = (1 << len(right))-1
    first_zero = [next(j for j in range(3) if not (y[0]>>j)&1) for y in right]
    parts = tuple(sum(1 << i for i,d in enumerate(first_zero) if d==j) for j in range(3))
    masks = (0,domain ^ parts[0],parts[0]^parts[1])
    assert all(masks[j]^masks[(j+1)%3] == domain^parts[j] for j in range(3))
    assert len({min(mask,domain^mask) for mask in masks})==3

    # Share the chart's actual primary zero-table site. Its value at the top
    # label records only the site's gauge, independently of any old SAT word.
    shared = primary_slots[trap_chart][0][0]
    reserved = (30*colors[trap_chart],160,161)
    tokens = {(0,reserved[0]): (shared,gauge_at_top[shared])}
    next_name = max(gauge_at_top)+1

    def token(mask,index,reverse):
        nonlocal next_name
        canonical = min(mask,domain^mask)
        key = canonical,index
        if key not in tokens:
            tokens[key] = next_name,rng.randrange(2)
            next_name += 1
        site,gauge = tokens[key]
        return -site if gauge ^ reverse ^ (canonical!=mask) else site

    left_cube = tuple(product((0,1),repeat=4))
    placements = []
    checks = 0
    for h in range(3*trap_rounds):
        j = h%3
        active = rng.randrange(2) if bank_choices is None else bank_choices[h]
        placements.append((j,active))
        # Positive forces left-zero positions; negative forces left-one.
        left = {(x,t,u,v): (x & (1-t) if active else 1-x) for x,t,u,v in left_cube}
        assert left[1,1,1,1] == 0 and set(left.values()) == {0,1}
        pulled = tuple(left[(y[0]>>j)&1,y[1]&1,y[2]&1,y[3]&1] for y in right)
        frame = []
        used_indices = set()
        for slot in range(30):
            side = int(slot>=15)
            special = slot%15==0 and side==active
            if special:
                first, second = masks[j],masks[(j+1)%3]
                a,b = reserved[j],reserved[(j+1)%3]
            else:
                optional = next(i for i,value in enumerate(pulled) if value!=side)
                first,second = 0,domain^(1<<optional)
                a = 200+60*h+2*slot
                b = a+1
            diff = first^second
            assert diff not in (0,domain)
            assert all(value!=side or (diff>>i)&1 for i,value in enumerate(pulled))
            checks += len(right)
            reverse = rng.randrange(2)
            frame.extend((token(first,a,reverse),token(second,b,reverse)))
            used_indices.update((a,b))
        assert len(used_indices)==len(set(map(abs,frame)))==60
        inventory.extend(((tuple(frame),1),(tuple(-v for v in frame),1)))
    triangle = tuple(tokens[min(x,domain^x),i][0] for x,i in zip(masks,reserved,strict=True))

    # Opaque signed names and a random permutation of the retained signed
    # frames prevent their producer's chart ordering from reaching the reader.
    perm = list(range(1,next_name))
    rng.shuffle(perm)
    gauge = {v:(perm[v-1],rng.randrange(2)) for v in range(1,next_name)}

    def relabel(v):
        w, phase = gauge[abs(v)]
        return -w if phase^(v<0) else w

    groups = [inventory[i:i+2] for i in range(0,len(inventory),2)]
    rng.shuffle(groups)
    opaque = [(tuple(relabel(lit) for lit in frame),weight) for group in groups for frame,weight in group]
    slots = tuple((c,tuple((abs(relabel(a)),abs(relabel(b)),p^gauge[a][1]^gauge[b][1])
                           for a,b,p in pairs)) for c,pairs in sorted(primary_slots.items()))
    return TriangleInput(tuple(numbered_rows(opaque,copies)),signed_old,links,tuple(placements),
                         tuple(abs(relabel(v)) for v in triangle),checks,slots)
