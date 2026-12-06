"""Print supported two-factor AND rows with an independently held mask-domain assignment."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, product
from math import ceil
from random import Random

import networkx as nx

from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from odd_sat_prices_on_multiply_signed_scopes import equally_incompatible_cycles
from one_supported_opposition_triangle_per_old_clause import triangle_inventory


@dataclass
class HeldDegreeProbe:
    frames: tuple
    swaps: tuple
    axes: tuple
    anchors: dict
    origins: dict
    hub: int
    indices: int
    least_spoke_change: int
    index_anchors: tuple
    distinct_unindexed_partners: int
    hub_domains: tuple
    possible_origins: dict

    def ordinary(self):
        rows = ordinary_rows(tuple(enumerate(self.frames)))
        return [(-p if self.swaps[j//30] else p, a, b) for j, (p, a, b) in enumerate(rows)]


def degree_inventory(seed=73631, *, exchange=False, duplicate=False, alphabet=224, unequal=False):
    old = tuple(equally_incompatible_cycles(5, 1, multiple=True))
    offset = max(abs(v) for row in old for v in row)
    second = tuple(tuple((abs(v)+offset)*(1 if v > 0 else -1) for v in row) for row in old)
    original = old + second
    axes = old[0] + second[0]
    tested_bit = 0 if unequal else 1
    frames, _, original_indices, owners = triangle_inventory(original, seed, include_owners=True)
    swaps = [0]*len(frames)
    rng = Random(seed + 13)
    rosters = []
    marker_graph = nx.Graph()
    for v, frame in zip(owners, frames[::2], strict=True):
        for k, (a,b) in enumerate(zip(frame[::2], frame[1::2])):
            marker_graph.add_edge(abs(a), abs(b), site=v, bank=int(k >= 15), pair=(a,b))
    anchors = {}
    for triangle in nx.connected_components(marker_graph):
        if len(triangle) != 3:
            continue
        records = [data for _,_,data in marker_graph.subgraph(triangle).edges(data=True)]
        row = tuple(sorted((r['site'] if r['bank'] else -r['site'] for r in records), key=abs))
        if row in (old[0], second[0]):
            for r in records:
                anchors[r['site']] = (r['pair'], r['bank'])
    assert set(axes) == set(anchors)
    first_new = max(marker_graph) + 1
    next_site = first_new
    gauge = {}
    mask = {}
    # A canonical spelling is independent of the origin when the same mask
    # truly occurs in two different signed products.
    canonical = {}
    held = {}
    spoke_changes = []
    all_labels = range(64)
    domain = [sum(1 << i for i in all_labels if i % 8 != h and i//8 != 0) for h in (0, 1)]

    def new(m, h, *, report=False):
        nonlocal next_site
        v = next_site
        next_site += 1
        mask[v] = m
        canonical[v] = min(m, domain[h]^m)
        gauge[v] = rng.getrandbits(1)
        if report:
            outside = domain[h] & ~domain[1^h]
            assert m & outside and (domain[h]^m) & outside
            held[v] = h
        return v

    # Query value, before any physical bank switch. The same source query
    # type can use the corresponding moving/spectator occurrences on either chart.
    def bit(query, i):
        if query == 'and':
            return int((i >> tested_bit & 1) == 0 and (i & 16) == 0)
        return (i >> axes.index(query)) & 1

    def forced(q, side, h):
        return sum(1 << i for i in all_labels if (domain[h] >> i & 1) and (1 ^ bit(q,i)) == side)

    def real_edge(a, b, q, side, h):
        change = mask[a] ^ mask[b]
        active = forced(q, side, h)
        assert active and change not in (0, domain[h]) and (change & active) in (0, active)
        reverse = rng.getrandbits(1)
        pair = []
        for v, flip in ((a, reverse), (b, reverse ^ (change & active == 0))):
            polarity = (mask[v] != min(mask[v], domain[h]^mask[v])) ^ gauge[v] ^ flip
            pair.append(-v if polarity else v)
        return tuple(pair)

    ref_mask = rng.getrandbits(64) & domain[0]
    ref_a = new(ref_mask,0)
    ref_b = new(ref_mask ^ forced('and',0,0),0)
    reference = real_edge(ref_a,ref_b,'and',0,0), 0
    # One repeated pair occurs in every nonlinear chart. Additional proper
    # pairs certify all but two colors of the fixed injection alphabet.
    if alphabet not in (224,512):
        raise ValueError("the degree controls use 224 or 512 injection indices")
    units = (alphabet-2)//2
    smaller = units//2-1
    larger = units-1-smaller
    contexts = ceil(larger/14)
    library = [[], []]
    index_anchors = [ref_a, ref_b]
    for side, number in ((0,smaller),(1,larger)):
        for _ in range(number):
            m = rng.getrandbits(64) & domain[0]
            a,b = new(m,0), new(m ^ forced('and',side,0),0)
            library[side].append(real_edge(a,b,'and',side,0))
            index_anchors.extend((a,b))
    assert len(index_anchors) == alphabet-2
    roots = []
    ball = []
    padding_names = {}
    slot_spellings = set()
    def emit(q, h, signed_pairs):
        arms = [[], []]
        donor, bank = reference if q == 'and' else anchors[q]
        arms[bank].append(donor)
        for a,b,side in signed_pairs:
            arms[side].append(real_edge(a,b,q,side,h))
        semantic_sites = [abs(v) for bank in arms for pair in bank for v in pair if abs(v) >= first_new]
        assert len(semantic_sites) == len(set(semantic_sites))
        rosters.append(semantic_sites)
        pad_slot = 0
        for side, arm in enumerate(arms):
            active = forced(q, side, h)
            while len(arm) < 15:
                m = rng.getrandbits(64) & domain[h]
                n = m ^ active
                a,b = new(m,h),new(n,h)
                arm.append(real_edge(a,b,q,side,h))
                for v in (a,b):
                    spelling = (canonical[v], pad_slot)
                    assert spelling not in slot_spellings
                    slot_spellings.add(spelling)
                    padding_names[v] = pad_slot
                    pad_slot += 1
            rng.shuffle(arm)
        frame = tuple(v for arm in arms for pair in arm for v in pair)
        assert len(set(map(abs, frame))) == 60
        frames.extend((frame, tuple(-v for v in frame)))
        # With the held all-one old assignment, precisely this side is active.
        active = 1 ^ bit(q,63)
        swaps.extend((active,active))

    colors = ((0,0,1),(0,1,1),(0,1,0))
    def add_triangle(root, h, queries, forbidden, report=False):
        cuts = [mask[root]]*3
        for i in all_labels:
            if domain[h] >> i & 1:
                j = next(k for k in range(3) if bit(queries[k],i) != forbidden[k])
                for k in range(3):
                    cuts[k] ^= colors[j][k] << i
        assert cuts[0] == mask[root]
        vertices = (root,new(cuts[1],h,report=report),new(cuts[2],h,report=report))
        for j, q in enumerate(queries):
            emit(q,h,[(vertices[j],vertices[(j+1)%3],1 ^ forbidden[j])])

    # Four false rows of the two-input gate share an empty copied mask. The
    # induced signed constraints give the truth table without disclosing its label.
    gate_root = new(0,0)
    for x,y in product((0,1),repeat=2):
        correct = int(x == 0 and y == 0)
        add_triangle(gate_root,0,(axes[tested_bit],axes[4],'and'),(x,y,1 ^ correct))

    hub_mask = (1 << 16) | (1 << 11) if unequal else 0
    hub = new(hub_mask,1 if unequal else 0)
    selected_offsets = set()
    for group in (0,1):
        h = 1 if unequal else group ^ int(exchange)
        optional = [i for i in all_labels if domain[h] >> i & 1 and bit('and',i)]
        outside = domain[h] & ~domain[1^h]
        # One stable pool of subsets in a true nine-point optional fiber.
        candidates = [sum(1 << i for i in s) for n in range(2,len(optional)+1) for s in combinations(optional,n)]
        candidates = [m for m in candidates if m & outside and m not in selected_offsets]
        # Vary on the three optional spectator labels outside the other moving
        # domain so that both future triangle tables retain exclusive names.
        tag = next(m for m in candidates if (m & outside).bit_count() == 2)
        root = new(hub_mask ^ tag,h,report=True)
        roots.append(root)
        leaves = rng.sample([m for m in candidates if (m^tag).bit_count() >= 2],256)
        if duplicate and group == 0:
            # Both representatives belong to this same optional coset. Every
            # printed incident sign is unchanged. Only their copied indices differ.
            leaves[1] = leaves[0]
        selected_offsets.update([tag,*leaves])
        vertices = [new(hub_mask ^ m,h,report=True) for m in leaves]
        ball.extend(vertices)
        for v in vertices:
            lists = [rng.sample(a,len(a)) for a in library]
            for j in range(contexts):
                # Each leaf sees every anchor across its received stars.
                # The hub and root take the other residual color on alternate frames.
                other = hub if j % 2 == 0 else root
                arms = [[reference[0]],[real_edge(other,v,'and',1,h)]]
                for side in (0,1):
                    pairs = lists[side]
                    arms[side].extend(pairs[(14*j+k)%len(pairs)] for k in range(14))
                    rng.shuffle(arms[side])
                frame = tuple(s for arm in arms for pair in arm for s in pair)
                assert len(set(map(abs,frame))) == 60
                frames.extend((frame,tuple(-s for s in frame)))
                swaps.extend((1,1))
            spoke_changes.append((mask[v]^mask[hub]).bit_count())
        add_triangle(root,h,axes[:3], tuple(h>>j & 1 for j in range(3)), True)
        add_triangle(root,h,axes[3:], (0,0,0), True)
    # Assign the actual copied injection indices after laying out the rosters.
    # Semantic names of equal folded spelling must also take different indices.
    conflicts = nx.Graph()
    for roster in rosters:
        conflicts.add_nodes_from(roster)
        conflicts.add_edges_from(combinations(roster,2))
    conflicts.add_nodes_from(roots + ball + [hub, ref_a, ref_b])
    spellings = defaultdict(list)
    for v in conflicts:
        spellings[canonical[v]].append(v)
    for names in spellings.values():
        conflicts.add_edges_from(combinations(names,2))
    # Old marker indices are 0..original_indices-1. In the calibration stars,
    # only a reference pair, a hub/root and one leaf occur among the semantic sites.
    # A single index for all spoke partners is consistent with every printed star.
    palette = alphabet
    root_color, leaf_color = original_indices, original_indices+1
    color = dict.fromkeys(roots+[hub],root_color) | dict.fromkeys(ball,leaf_color)
    if duplicate:
        color[ball[1]] = palette
    color.update({ref_a:original_indices+2, ref_b:original_indices+3})
    for v in sorted(conflicts,key=lambda n:(-conflicts.degree(n),n)):
        if v not in color:
            used = {color[y] for y in conflicts[v] if y in color}
            color[v] = next(i for i in range(original_indices,palette) if i not in used)
    pad_start = max(c for c in color.values() if c < palette)+1
    color.update({v:pad_start+j for v,j in padding_names.items()})
    assert max(color.values()) < palette + int(duplicate)
    spare = sorted(set(range(palette))-{root_color,leaf_color,color[ref_a],color[ref_b]})
    color.update(dict(zip(index_anchors[2:],spare,strict=True)))
    assert len({color[v] for v in index_anchors}) == palette-2
    assert all(color[a] != color[b] for a,b in conflicts.edges)
    assert len({(canonical[v],color[v]) for v in canonical}) == len(canonical)
    # Every old ordinary spelling is constant along one of its coordinate axes.
    # Library masks, the only new names reusing an old index, vary along both.
    for v in index_anchors:
        for axis in (0,1):
            assert any(len({canonical[v]>>i & 1 for i in all_labels
                            if domain[0]>>i & 1 and ((i%8) if axis==0 else (i//8)) == j}) > 1
                       for j in range(8))
    for frame in frames[2*len(owners)::2]:
        present = [color[abs(v)] for v in frame if abs(v) >= first_new]
        assert len(present) == len(set(present))
        if any(abs(v)<first_new for v in frame):
            assert all(i>=original_indices for i in present)
    names = Random(seed+311).sample(range(1,next_site),next_site-1)
    def rename(v):
        return names[abs(v)-1] if v > 0 else -names[-v-1]
    output = tuple(tuple(map(rename,frame)) for frame in frames)
    public_anchors = {v:(tuple(map(rename,pair)),side) for v,(pair,side) in anchors.items()}
    domains = {}
    for h,s in product((0,1),repeat=2):
        domains[h,s] = sum(1 << i for i in all_labels if i%8 != h and i//8 != s)
    def containing(v):
        name = canonical[v]
        return tuple(key for key,d in domains.items() if name & ~d == 0 and name == min(name,d^name))
    return HeldDegreeProbe(output,tuple(swaps),axes,public_anchors,{rename(v):h for v,h in held.items()},
                           rename(hub),palette+int(duplicate),min(spoke_changes),tuple(map(rename,index_anchors)),
                           len({canonical[v] for v in ball}),containing(hub),
                           {rename(v):containing(v) for v in held})
