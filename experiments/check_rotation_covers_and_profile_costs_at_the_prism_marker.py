"""Compare disjoint rotation covers with literal matching lists and prior parity tables."""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random

import networkx as nx

from affine_component_profiles_for_three_shore_sat_matchings import component_matching
from check_rotations_on_exchanged_latin_prism_cells import enumerate_choices
from exchanged_latin_blocks_at_the_prism_marker import exchange, parallel, routing, small_pair
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, exact_permanent
from rotation_covers_for_exchanged_latin_prism_colors import RotationCover
from three_shore_sat_matching_by_independent_color_parities import parity_basis, ranked_matching


def literal(rows):
    cells = range(len(rows)//9)
    for assignment in product(permutations(range(3)),repeat=len(cells)):
        chosen = tuple(9*i+3*j+p[j] for i,p in enumerate(assignment) for j in range(3))
        yield chosen,len({rows[e][2] for e in chosen})==len(chosen)


def from_parts(table,bit):
    for part in table.parts[bit]:
        m = part.matching
        for mates in permutations(m.right):
            for selected in product(*(m.ports.get((u,v),()) for u,v in zip(m.left,mates))):
                labels = part.fixed+tuple(e for w,_ in selected for e in part.fill[w])
                yield tuple(sorted(labels))


def check(rows,marker,rng,shuffle=False):
    t = RotationCover(rows,marker)
    expected = [Counter(),Counter()]
    for ids,valid in literal(rows):
        assert t.overlap(ids)==int(valid)
        if valid:
            expected[int(marker in ids)][ids] += 1
    assert t.counts(exact_permanent)==tuple(map(len,expected))
    for bit,wanted in enumerate(expected):
        assert Counter(from_parts(t,bit))==wanted
        if wanted:
            assert t.sample(rng,bit) in wanted
        else:
            try:
                t.sample(rng,bit)
            except EmptyShore:
                pass
            else:
                raise AssertionError("draw from impossible sector")
    if shuffle:
        order = list(range(len(rows)))
        rng.shuffle(order)
        changed = [tuple((j,v*11+7) for j,v in enumerate(rows[e])) for e in order]
        a = RotationCover(changed,order.index(marker))
        for bit,sector in enumerate(expected):
            assert Counter(tuple(sorted(order[e] for e in word))
                           for word in from_parts(a,bit))==sector
    return t.counts(exact_permanent)


def compare():
    rng = Random(486)
    choices = list(product(range(3),repeat=3))
    hist = Counter()
    for tags in product(choices,repeat=2):
        t = exchange(parallel(),tags)
        pair = check(t,1,rng,True)
        assert pair==enumerate_choices(parallel(),tags)
        hist[pair] += 1
    assert hist[2,1]==144 and hist[0,0]==36
    print("all two-cell choices and simultaneous empty controls",hist)
    for tags,expected in [([(0,1,2)]*6,(4,2)),([(0,0,1)]+[(0,1,2)]*5,(0,2))]:
        t = exchange(routing(nx.complete_bipartite_graph(3,3)),tags)
        assert check(t,1,rng,True)==expected
    for t,marker,g in small_pair():
        table = RotationCover(t,marker)
        assert g.program.advances(3)
        assert table.overlap(tuple(i for i in range(len(t)) if g.decode(
            g.program.default)>>i&1),0)
    # Malformed colors must not be silently accepted.
    rows = list(exchange(parallel(),[(0,1,2)]*2))
    x,y,c = rows[0]
    rows[0] = x,y,rows[10][2]
    try:
        RotationCover(rows,0)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted malformed incidence")


def price(graph):
    m = len(graph)
    t = exchange(routing(graph),[(0,1,2)]*m)
    ranks = tuple(len(parity_basis(t,range(9*m),i,j)[0]) for i,j in combinations(range(3),2))
    target = (3*m-2,2*m,2*m-1)
    assert ranks==target,(ranks,target)
    old = ranked_matching(3*m,t)
    assert old.status=="rank cap"
    local = component_matching(3*m,t,maximum_local_rank=4)
    assert local.status=="nonaffine or over cap"
    if m>=8:
        assert component_matching(3*m,t)==local
    table = RotationCover(t,1)
    counts = table.counts(exact_permanent)
    color = nx.bipartite.color(graph)
    matrix = tuple(tuple(int(graph.has_edge(u,v)) for v in graph if not color[v])
                   for u in graph if color[u])
    assert sum(counts)==exact_permanent(matrix)
    print("connected host",m,"ranks",ranks,local.status,"cover counts",counts)


if __name__=="__main__":
    compare()
    price(nx.complete_bipartite_graph(3,3))
    for n in (4,6,8,10):
        price(nx.circular_ladder_graph(n))
