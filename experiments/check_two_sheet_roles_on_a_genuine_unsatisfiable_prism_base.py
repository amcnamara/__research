"""Control the earlier mask-invariant center and the acquired typed words on a signed cover."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil
from random import Random

import networkx as nx

from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from recovering_the_old_formula_from_signed_prism_conflicts import independent_majority_word
from optimized_pivot_prices_for_odd_sat_characters import reference_price
from projected_clause_labels_on_the_compact_sat_source import tuple_price_enclosure
from two_point_clause_roles_on_the_received_signed_sat_prism import role_equations, signed_clause_types, two_point_roles


def minimal_seven_site_source():
    # Columns of M_{3,2,3}, Zhang--Peitl--Szeider, Appendix A.3.
    return ((-3,-4,-5),(-2,-4,-7),(-1,-6,-7),(-2,-4,7),(-1,-6,7),(-3,-5,6),
            (-2,4,5),(-1,3,6),(2,-3,5),(1,4,-5),(1,2,3))


def proper_five_base():
    rows = list(minimal_seven_site_source())
    rows[3] = (-2,-4,9)
    rows[5] = (-3,-5,8)
    rows.extend(((-8,6,9),(-8,6,-9),(-9,7,8),(-9,7,-8)))
    assert set(Counter(abs(v) for r in rows for v in r).values())=={5}
    return tuple(rows)


def two_sheet_rows(base,modes):
    rows = []
    types = signed_clause_types(base)
    for row,t in zip(base,types,strict=True):
        for sheet in (0,1):
            lifted = []
            for j,lit in enumerate(row):
                delta = 0 if j==0 else modes[t]>>(j-1)&1
                name = 2*(abs(lit)-1)+1+(sheet^delta^(lit<0))
                lifted.append(-name if lit<0 else name)
            rows.append(tuple(lifted))
    return tuple(rows)


def occurrence_graph(rows):
    graph = nx.Graph()
    for j,row in enumerate(rows,1):
        graph.add_edges_from((-j,abs(v)) for v in row)
    return graph


def connected_cover(base,modes,layers,seed):
    double = two_sheet_rows(base,modes)
    return connected_lift_of_double(double,layers,seed)


def connected_lift_of_double(double,layers,seed, *, join_edge=None):
    return connected_lift_of_sheets(double,2,layers,seed,join_edge=join_edge)


def connected_lift_of_sheets(template,sheets,layers,seed, *, join_edge=None):
    graph = occurrence_graph(template)
    assert nx.is_connected(graph)
    if join_edge is None:
        cycle = nx.cycle_basis(graph)[0]
        row_id,site = sorted(cycle[:2])
        join = -row_id-1
    else:
        join,site = join_edge
        graph.remove_edge(-join-1,site)
        assert nx.is_connected(graph)
    rng = Random(seed)
    names = {}
    for old in sorted({1+(abs(v)-1)//sheets for r in template for v in r}):
        perm = list(range(sheets*layers))
        rng.shuffle(perm)
        for layer in range(layers):
            for sheet in range(sheets):
                names[layer,sheets*(old-1)+1+sheet] = sheets*layers*(old-1)+1+perm[sheets*layer+sheet]
    rows = []
    for layer in range(layers):
        for j,row in enumerate(template):
            renamed = []
            for lit in row:
                tag = (layer+int(j==join and abs(lit)==site))%layers
                name = names[tag,abs(lit)]
                renamed.append(-name if lit<0 else name)
            rows.append(tuple(renamed))
    rng.shuffle(rows)
    assert nx.is_connected(occurrence_graph(rows))
    return tuple(rows)


def find_modes(base):
    types = sorted(set(signed_clause_types(base)))
    rng = Random(525173)
    for _ in range(256):
        modes = {t:rng.randrange(1,4) for t in types}
        double = two_sheet_rows(base,modes)
        if all(fixed_opposition(double,*slots) is None for slots in combinations(range(3),2)):
            return modes
    raise AssertionError("no fixture separated the constant literal patterns")


def fixed_opposition(rows,i,j):
    graph = nx.Graph()
    for row in rows:
        a,b = row[i],row[j]
        parity = 1^(a<0)^(b<0)
        if graph.has_edge(abs(a),abs(b)) and graph[abs(a)][abs(b)]["parity"]!=parity:
            return None
        graph.add_edge(abs(a),abs(b),parity=parity)
    word = {}
    for part in nx.connected_components(graph):
        root = min(part)
        word[root] = 0
        for a,b in nx.bfs_edges(graph,root):
            word[b] = word[a]^graph[a][b]["parity"]
    if any(word[a]^word[b]!=e for a,b,e in graph.edges.data("parity")):
        return None
    return word


def all_word_losses(rows):
    variables = sorted({abs(v) for r in rows for v in r})
    return Counter(loss(rows,dict(zip(variables,bits,strict=True))) for bits in product((0,1),repeat=len(variables)))


def previous_center_prices():
    w = F(1,2_482_500)
    first = 10**17
    a = first*w
    floor = 38_500_000_000
    last_exponent = 25+1810*(2**25-1)
    assert floor*F(15849,10000)>last_exponent+3500
    fair = F(27065987806868645,2**58)
    def lower(mean,k):
        assert mean>k
        rho = mean/(mean-k)**2+F(1,2**99)
        return fair-(15*rho+F(200,2**25))/2-F(1,10**9)
    exact = lower(a,floor)
    nearest = tuple_price_enclosure((2_978_999,0,1),first)[0]-F(32,2**25)
    assert min(nearest,exact)>F(3,32)
    # True signed transfer for the registered rare-error character at this same center.
    epsilon = F(1,2**40)
    transfer = 915*(3*epsilon+5*epsilon/(1-epsilon))+15*epsilon
    upper_log = F(1253,1000)*(a+4_000_000)+2
    quiet = 1-F(ceil((upper_log-25)/1810),2**25)
    truncated = reference_price(quiet)+F(15,2)*(F(2,2**100)+F(5,2**25))+transfer+F(30,10**10)
    assert 10**10<a<F(14,57)*191_100_000_000 and truncated<F(45,16)
    later = 5*first
    floor = 184_000_000_000
    assert F(floor,3)>last_exponent+3500
    cost = lower(later*w,floor)
    assert cost>F(3,32)
    sound_floor = 39_840_942_307_692_308
    color = lower(F(324,9_930_000)*sound_floor,floor)
    assert color>F(3,32)
    return float(a),float(exact),float(nearest),float(truncated),float(cost),float(color)


def fiber_tests():
    base = proper_five_base()
    distribution = all_word_losses(base)
    assert sum(distribution.values())==512 and min(distribution)==1
    center = independent_majority_word(base)
    assert loss(base,center)==1
    modes = find_modes(base)
    double = two_sheet_rows(base,modes)
    keys,_,checks = role_equations(double,signed_clause_types(double))
    solutions = []
    for c in product(range(4),repeat=len(keys)):
        z = 1|sum(value<<(1+2*j) for j,value in enumerate(c))
        if all(not ((z&eq).bit_count()%2) for eq in checks):
            solutions.append(c)
    assert solutions==[(0,1,2,2,1,3,0),(3,1,3,3,2,2,1)]
    results = []
    for k in (1,3,5,17,31):
        rows = connected_cover(base,modes,k,77316+k)
        previous = independent_majority_word(rows)
        assert all(bit==center[(v-1)//(2*k)+1] for v,bit in previous.items())
        record = {}
        good = two_point_roles(rows,record=record)
        assert good is not None and loss(rows,good)==0
        assert two_point_roles(rows,types=[0]*len(rows)) is None
        assert all(fixed_opposition(rows,*slots) is None for slots in combinations(range(3),2))
        assert all(named_two_sat(previous,[(r[i],r[j]) for r in rows]) is None for i,j in combinations(range(3),2))
        assert loss(rows,previous)==2*k
        # Change every old gauge independently. The canonical signatures and their solution survive.
        rng = Random(525171+k)
        flips = {v:rng.randrange(2) for v in previous}
        switched = [tuple(-lit if flips[abs(lit)] else lit for lit in r) for r in rows]
        other = two_point_roles(switched)
        assert other is not None and loss(switched,other)==0
        results.append((k,len(rows),record["types"],record["trials"],record["equations"],loss(rows,previous)))
    hostile = tuple(literal_row((1,2,3),h) for h in (0,1,2,3,4))
    assert two_point_roles(hostile) is None and loss(hostile,independent_majority_word(hostile))==0
    return modes,sorted(distribution.items()),results


if __name__=="__main__":
    print("Unsatisfiable proper-five base, recovered phase constraints, row scores",fiber_tests(),flush=True)
    print("Exact, nearest and rare-error native prices at the previous center",previous_center_prices(),flush=True)
