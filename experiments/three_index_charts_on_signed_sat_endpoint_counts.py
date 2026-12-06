"""Print selected genuine mask pairs with three independent index spellings and a held provenance."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, permutations
from random import Random

import networkx as nx

from check_punctured_endpoint_counts_on_signed_sat_prints import two_domain_graph
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows


def separating_edges(pairs):
    graph = nx.Graph()
    records = defaultdict(list)
    for j,pair in enumerate(pairs):
        for bit,arm in enumerate(pair):
            for a,b,h in sorted(arm):
                graph.add_edge(a,b)
                records[a,b].append((j,bit,h))
    clique = next(c for c in nx.enumerate_all_cliques(graph) if len(c) == 4)
    subgraph = nx.minimum_spanning_tree(graph)
    subgraph.add_edges_from(combinations(clique,2))
    while True:
        seen = {}
        for a in sorted(graph):
            b = seen.setdefault(frozenset(subgraph[a]),a)
            if a != b:
                diff = set(graph[a]) ^ set(graph[b])
                if not diff:
                    raise ValueError("the full chart has indistinguishable open neighborhoods")
                w = min(diff)
                subgraph.add_edge(a if w in graph[a] else b,w)
                break
        else:
            break
    return [(a,b,*min(records[a,b])) for a,b in sorted(tuple(sorted(e)) for e in subgraph.edges)]


@dataclass
class IndexChart:
    frames: list
    injection: dict
    core: dict
    source: dict
    spelling: dict
    support: tuple
    flips: tuple
    checked_atoms: int

    def ordinary(self):
        return ordinary_rows(tuple(enumerate(self.frames)))


def indexed_hole_chart(quantities, *, all_six=False, joint_registers=False, both_index_arms=False):
    if tuple(sorted(quantities)) != (2,3):
        raise ValueError("expected two signed multiplicities of total degree five")
    if joint_registers and not all_six:
        raise ValueError("common registers require the all-six inventory")
    data,source,base_spelling = two_domain_graph(with_matching_probes=True,with_index_chart=True,
                                                  both_index_arms=both_index_arms)
    sites,pairs,flips,_,matching = data
    rng = Random(130141)
    names = iter(rng.sample(range(1,40000),4000))
    injection,core,spelling,clones = {},{},{},{}
    occupied = set()
    for a in sorted(sites):
        for i in range(3):
            v = next(names)
            phase = rng.randrange(2)
            clones[a,i] = v
            core[v] = a,i,phase
            mask,g = base_spelling[a]
            injection[v],spelling[v] = i,(mask,g ^ phase)
            occupied.add(mask)
    domain,forced = source[0]

    def conditional_pad(conditions,i,j):
        optional = domain
        for q,side in conditions:
            optional &= domain ^ forced[q] if side else forced[q]
        assert optional
        # A nonempty optional change gives a proper positive-noise token on every named arm.
        unflipped = optional & -optional
        first = rng.getrandbits(4096) & domain
        second = first ^ domain ^ unflipped
        masks = tuple(min(m,m ^ domain) for m in (first,second))
        assert masks[0] != masks[1] and not occupied.intersection(masks)
        occupied.update(masks)
        a,b = next(names),next(names)
        ga,gb = rng.randrange(2),rng.randrange(2)
        injection[a],injection[b] = i,j
        spelling[a],spelling[b] = (masks[0],ga),(masks[1],gb)
        return a,b,(first != masks[0]) ^ (second != masks[1]) ^ ga ^ gb

    def make_pad(queries,side,i,j):
        return conditional_pad(((q,side) for q in queries),i,j)

    # Ordinary carriers use 14 compulsory pairs on each arm. The two replaceable
    # pairs share their index pair and never occur together.
    menus = {}
    for kind,indices in [('support',range(5)),('fresh',range(3)),('lift',range(5))]:
        for q in indices:
            arms = []
            for bit in (0,1):
                start = 3+28*bit
                arm = [make_pad([q],bit,start+2*t,start+2*t+1) for t in range(14)]
                if all_six:
                    arm.append(tuple(make_pad([q],bit,59,k) for k in range(3)))
                else:
                    arm.append(make_pad([q],bit,59,60))
                arms.append(arm)
            menus[kind,q] = arms
    # This calibration library is valid on either spectator question. Its
    # first 15 and last 14 pairs are present in every calibration frame.
    if all_six:
        anchors = ([make_pad([3,4],0,3+2*i,4+2*i) for i in range(14)],
                   [make_pad([3,4],1,31+2*i,32+2*i) for i in range(14)])
        center,mate,h = make_pad([3,4],0,59,0)
        wheel = [(center,mate,h)]
        for k in (1,2):
            v = next(names)
            mask,g = spelling[mate]
            phase = rng.randrange(2)
            spelling[v],injection[v] = (mask,g^phase),k
            wheel.append((center,v,h^phase))
    else:
        anchors = ([make_pad([3,4],0,3+2*i,4+2*i) for i in range(15)],
                   [make_pad([3,4],1,33+2*i,34+2*i) for i in range(14)])
    events = []

    def append(kind,q,bit,e,i,j,qty=1):
        a,b,h = e
        a,b = clones[a,i],clones[b,j]
        token = a,b,h ^ core[a][2] ^ core[b][2]
        arm = bit ^ flips[q]
        if kind == 'anchor':
            assert arm == 1
            left = [*anchors[0],wheel[3-i-j]] if all_six else list(anchors[0])
            banks = [left,[*anchors[1],token]]
        else:
            banks = [list(group) for group in menus[kind,q]]
            banks[arm][-1] = token
            if all_six:
                banks[arm^1][-1] = banks[arm^1][-1][3-i-j]
        events.extend([(q,banks)]*qty)

    placements = tuple(permutations(range(3),2)) if all_six else ((0,1),)
    for q,pair in enumerate(pairs):
        for bit,arm in enumerate(pair):
            for e in sorted(arm):
                for i,j in placements:
                    append('support',q,bit,e,i,j)
    for q in range(3):
        for bit in (0,1):
            for hole,qty in zip((0,7),quantities,strict=True):
                for e,m in sorted(matching[hole][q][bit].items()):
                    assert m == 2
                    for i,j in placements:
                        append('fresh',q,bit,e,i,j,qty)
    if not all_six:
        for a,b,q,bit,h in separating_edges(pairs):
            for i,j in permutations(range(3),2):
                append('lift',q,bit,(a,b,h),i,j)
    covered = set()
    for q in (4,3):
        bit = 1 ^ flips[q]
        for e in sorted(pairs[q][bit]):
            a,b,_ = e
            if not {a,b} <= covered:
                for i in range(3):
                    append('anchor',q,bit,e,i,(i+1)%3)
                covered.update((a,b))
    assert covered == sites
    if joint_registers:
        from common_index_registers_on_weighted_sat_endpoint_files import register_events
        events.extend(register_events(conditional_pad,menus))

    def genuine(q,arm,a,b,h):
        x,g = spelling[a]
        y,k = spelling[b]
        for d,forces in source.values():
            if (x|y) & ~d or max(x-(x^d),y-(y^d)) > 0:
                continue
            forced_mask = forces[q] if arm else d ^ forces[q]
            delta = (x^y) & forced_mask
            if x != y and delta in (0,forced_mask) and h == (int(delta==0) ^ g ^ k):
                return True
        return False

    checked = set()
    rng.shuffle(events)
    frames = []
    for q,banks in events:
        frame = []
        for arm,bank in enumerate(banks):
            ordered = list(bank)
            rng.shuffle(ordered)
            for a,b,h in ordered:
                trial = (q,arm,a,b,h)
                if trial not in checked:
                    assert genuine(*trial), trial
                    checked.add(trial)
                reverse = rng.randrange(2)
                frame.extend((-a if reverse else a,-b if reverse ^ h else b))
        if rng.randrange(2):
            frame = frame[30:]+frame[:30]
        assert len({injection[abs(v)] for v in frame}) == 60
        frames.extend((tuple(frame),tuple(-v for v in frame)))
    used = {abs(v) for frame in frames for v in frame}
    return IndexChart(frames,{v:injection[v] for v in used},core,source,
                      {v:spelling[v] for v in used},tuple(pairs),tuple(flips),len(checked))
