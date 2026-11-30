"""Check exact forcing, measured five-site cells and two clause-only microscopic readouts."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb
from random import Random

import networkx as nx
import z3

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from forcing_four_literal_clauses_on_five_neighbor_sat_cells import THREE, FOUR, force_four, regular_pair_print, split_formula
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from matched_components_at_the_clause_cutoff import maximum_matching
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from words_for_five_distinct_neighbors_of_a_repeated_sat_pair import FiveNeighborSource, repeated_pair_triangle_words, true_at


def local_truths():
    scores = overcharged = 0
    for corners in permutations(range(4)):
        for signs in product((0,1), repeat=5):
            rows = tuple(((-1 if h&1 else 1), (-2 if h&2 else 2), (-1 if signs[j] else 1)*(3+j))
                         for j,h in enumerate((*corners, corners[-1])))
            for bits in product((0,1), repeat=5):
                truth = tuple(x ^ g for x,g in zip(bits, signs, strict=True))
                residual = int(not any(truth[:3]) and not all(truth[3:]))
                costs = [literal_score(rows, dict(enumerate((a,b,*bits),1))) for a,b in product((0,1),repeat=2)]
                assert min(costs) == residual
                sum_of_two = sum(not any((*truth[:3],t)) for t in truth[3:])
                overcharged += sum_of_two != residual
                scores += len(costs)
    return scores, overcharged


def checked_template(instructions, width):
    rows, words = split_formula(instructions, width)
    counts = Counter(abs(lit) for row in rows for lit in row)
    assert max(counts.values()) == width+1 and len(counts)+1 == len(rows)
    assert all(len(set(map(abs,row))) == width for row in rows)
    for j, word in enumerate(words):
        bad = [i for i,row in enumerate(rows) if not any(true_at(lit,word) for lit in row)]
        assert bad == [j]

    # An independent SAT query checks the actual emitted clauses, and the exposed literal
    # after deletion is forced false without fixing any of the other private coordinates.
    named = {v:z3.Bool(f"x{v}") for v in counts}
    literals = lambda row: [named[abs(v)] if v > 0 else z3.Not(named[-v]) for v in row]
    solver = z3.Solver()
    solver.add(*(z3.Or(*literals(row)) for row in rows[1:]))
    assert solver.check() == z3.sat
    for item in literals(rows[0]):
        assert solver.check(item) == z3.unsat
    solver.add(z3.Or(*literals(rows[0])))
    assert solver.check() == z3.unsat
    return rows, (len(rows),len(counts),sum(len(x) for x in words))


def verify_geometry(compiled):
    rows = compiled.rows
    counts = Counter(abs(v) for row in rows for v in row)
    assert set(counts.values()) == {5}
    assert len(rows) == len({tuple(sorted(map(abs, row))) for row in rows})
    graph = nx.Graph()
    for row in rows:
        a,b,c = map(abs,row)
        graph.add_edges_from(((a,b),(b,c)))
    assert nx.is_connected(graph)
    model = FiveNeighborSource(Counter(rows))
    assert set(model.singletons) == set(compiled.singletons)
    assert len(model.active) == compiled.active_cells and len(model.cells) == compiled.active_cells+compiled.free_cells
    return model


def pinned_original(source, all_words):
    promoted = force_four(source)
    physical = regular_pair_print(promoted.rows)
    cells = verify_geometry(physical)
    roots, reduced = cells.aligned_system()
    assert max(Counter(abs(v) for row in reduced.values() for v in row).values()) == 5
    assert all(len(row) == 4 for row in reduced.values())
    for z,x in physical.copies.items():
        assert roots[z] == roots[x]
    old_scores = []
    for original_word in all_words:
        reference = literal_score(source,original_word)
        core = original_word | promoted.private
        assert reference == literal_score(promoted.rows,core)
        single = {v:core.get(v, 0) for v in physical.singletons}
        single.update({new:core[old] for new,old in physical.copies.items()})
        witness, score = cells.complete(single)
        assert score == reference == literal_score(physical.rows,witness)
        # Unaligning every fourth copy can only add failed core clauses.
        for v in physical.copies:
            single[v] ^= 1
        changed, loss = cells.complete(single)
        assert loss == literal_score(physical.rows,changed) >= reference
        old_scores.append(score)
    return len(physical.rows),tuple(old_scores)


def definite_gap(short):
    _, words = split_formula(THREE,3)
    bad_rows, costs = pinned_original(short, [words[0]])
    assert costs == (1,)
    yes = [tuple(map(abs,r)) for r in short]
    good_rows, costs = pinned_original(yes, [{i:1 for i in words[0]}])
    assert bad_rows == good_rows and costs == (0,)
    # The three source sign changes never alter a physical incidence in the paired construction.
    def scopes(source):
        return [tuple(map(abs,r)) for r in regular_pair_print(force_four(source).rows).rows]
    assert scopes(short) == scopes(yes)
    small = [(1,2,3)]*3 + [(-1,-2,-3),(-1,2,3)]
    size, prices = pinned_original(small, [dict(enumerate(bits,1)) for bits in product((0,1),repeat=3)])
    assert size == 2568*len(small) and set(prices) == {0,1,3}
    return bad_rows, size, prices


def four_cells(frustration):
    # All five third names occur at all five cells, once per cell. The two signed requests
    # on names 4 and 5 form either one class or two inconsistent parallel equations.
    rows = []
    for i in range(5):
        pair = 6+2*i,7+2*i
        corners = (0,1,2,3,3) if i < 4 else (0,1,2,0,1)
        for j,h in enumerate(corners):
            phase = (i+j)%2
            if j == 4 and i < 4:
                phase = (i+3)%2 ^ (frustration >> i & 1)
            rows.append((pair[0]*(-1 if h&1 else 1), pair[1]*(-1 if h&2 else 1), (1+j)*(-1 if phase else 1)))
    return rows


def parallel_signs():
    comparisons = 0
    for switch in range(16):
        source = FiveNeighborSource(Counter(four_cells(switch)))
        fit = source.fit()
        assert fit.aligned == (switch in (0,15)) and fit.loss == 0
        for x in product((0,1),repeat=5):
            word = dict(enumerate(x,1))
            extended, optimum = source.complete(word)
            assert optimum == literal_score(source.rows,extended)
            for cell in source.cells:
                actual = [sum(not true_at(lit,word) for lit in arm) for arm in cell.arms]
                assert cell.best_corner(word) == (actual.index(min(actual)),min(actual))
                comparisons += 4
    return comparisons


def impossible_single_requests(short):
    variables = sorted({abs(v) for r in short for v in r})
    assert len(variables) == 15
    # This enumeration uses only the three signed singleton requests of each active cell.
    masks = [(sum(1 << (v-1) for v in row if v>0),sum(1 << (-v-1) for v in row if v<0)) for row in short]
    full = (1 << len(variables))-1
    optimum = min(sum(not ((x & yes)|((full^x)&no)) for yes,no in masks) for x in range(full+1))
    signed_four = [(*r,(16+i//4)*(1 if i%2 else -1)) for i,r in enumerate(short)]
    printed = regular_pair_print(signed_four)
    source = verify_geometry(printed)
    singles = {j:tuple(map(abs,request[0])) for j,request in source.active.items()}
    older, _ = maximum_matching(singles,singles)
    fresh = source.fit()
    assert optimum == 1 and len(older) < len(singles) == fresh.matched == 16
    assert fresh.loss == source.cost(fresh.word) == 0 and fresh.maximum_degree == 4
    return printed, (full+1,optimum,len(older),fresh.matched,len(source.cells),len(source.rows))


def nearest_collision(short, compiled):
    # Repetitions of the same obstructed single-request formula are joined only by free cells.
    core = [(*r,(16+i//4)*(1 if i%2 else -1)) for i,r in enumerate(short)]
    for k in (1,2,5,11):
        repeated = [tuple((abs(v)+20*j)*(1 if v>0 else -1) for v in row) for j in range(k) for row in core]
        linked = regular_pair_print(repeated)
        source = verify_geometry(linked)
        degrees = Counter(v for row in linked.rows for v in row)
        assert all(min(degrees[v],degrees[-v]) == 2 for v in {abs(x) for x in degrees})
        assert len(linked.rows) == 175*k and source.fit().loss == 0

    center = single_request_comparator(Counter(compiled.rows))
    incident = {}
    candidates = []
    for index,row in enumerate(compiled.rows):
        for lit in row:
            incident.setdefault(abs(lit),[]).append(index)
        candidates.append((None,) if any(true_at(lit,center) for lit in row) else tuple(map(abs,row)))
    refused = [i for i,menu in enumerate(candidates) if len(menu) == 3]
    assert len(refused) == 1
    collisions = []
    for flipped in candidates[refused[0]]:
        def projected(index, site):
            return center[site] ^ (refused[0] == index and flipped == site)
        same = sum(projected(i,abs(lit)) == projected(j,abs(lit))
                   for i,row in enumerate(compiled.rows) for lit in row for j in incident[abs(lit)])
        assert same <= 2623
        collisions.append(same)

    distribution = [Fraction(comb(15,i)*3**(15-i), 4**15) for i in range(16)]
    mu = sum(sum(distribution[i:])**2 for i in range(1,16))
    eps,delta = Fraction(1,2**40),Fraction(1,2**25)
    variation = 3*eps + 5*eps/(1-eps)
    beta = Fraction(2623,2625)
    threshold = (mu-915*variation-Fraction(45,16)/(1-eps))*Fraction(2,15)-delta
    assert beta**19398 < threshold**2 <= beta**19397
    lower = (1-eps)*(mu-915*variation-Fraction(15,2)*(delta+beta**10000))
    assert lower > Fraction(28134,10000)
    return collisions,19398,float(lower)


def scheduled_triangle_lift(inventory):
    """Five copies with prescribed legal signed quotas, recovering both clones of every shared mask."""
    sites = {}
    visits = {}
    for i in range(0,len(inventory),2):
        assert inventory[i+1] == tuple(-lit for lit in inventory[i])
        for lit in inventory[i]:
            visits.setdefault(abs(lit),[]).append(i//2)
    graph = nx.MultiGraph()
    for v,pivots in visits.items():
        if len(pivots) == 2:
            graph.add_edge(*pivots, key=v)
        else:
            assert len(pivots) == 1
    assert set(dict(graph.degree()).values()) == {10}
    outgoing = {pivot:[] for pivot in graph}
    for component in nx.connected_components(graph):
        for u, _, v in nx.eulerian_circuit(graph.subgraph(component),keys=True):
            outgoing[u].append(v)
    # The five edges of a tree on two sets of three bins have independent incidence columns.
    bins = ((1,1),(1,2),(1,3),(2,1),(3,1))
    for u, names in outgoing.items():
        for v, positions in zip(sorted(names),bins,strict=True):
            sites[v] = u,positions
    placements = {}
    for i, frame in enumerate(inventory):
        for replica in range(5):
            for lit in frame:
                v = abs(lit)
                clone = 0
                if v in sites:
                    owner, positions = sites[v]
                    clone = int(replica == positions[i%2]) if owner == i//2 else int(replica != 4)
                placements.setdefault(lit,[]).append(clone)
    return SocketLift(inventory,5,10,placements=placements,by_sign=True)


def raw_pair_words(compiled):
    rng = Random(62013)
    alphabet = sorted({abs(v) for row in compiled.rows for v in row})
    names = dict(zip(alphabet,rng.sample(range(500,2500),len(alphabet)),strict=True))
    names = {v:n if rng.randrange(2) else -n for v,n in names.items()}
    old = [tuple(names[abs(v)]*(1 if v>0 else -1) for v in row) for row in compiled.rows]
    rng.shuffle(old)
    inventory, verified, index_count = triangle_inventory(old,4726)
    port_counts = Counter(abs(lit) for frame in inventory for lit in frame)
    two_copy_degree = 4
    assert all((2*n) % two_copy_degree == 0 for n in port_counts.values())
    needed_differences = sum((2*n)//two_copy_degree-1 for n in port_counts.values())
    available_differences = len(inventory)
    assert (needed_differences, available_differences) == (525, 210)
    lift = scheduled_triangle_lift(inventory)
    rows = ordinary_rows(tuple(lift.materialize()))
    flips = {v for v in sorted({abs(v) for row in rows for v in row}) if rng.randrange(2)}
    raw = [tuple(-v if abs(v) in flips else v for v in row) for row in rows]
    outputs = []
    for decorated in (False,True):
        _,_,blocks = print_native(raw,decorated)
        stream = [tuple(reversed(row)) for block in blocks for row in block]
        del blocks
        rng.shuffle(stream)
        result = repeated_pair_triangle_words(stream)
        assert result is not None and result.costs == (0,0) and result.old_loss == result.shared_cost == 0
        assert len(result.clauses) == sum(result.clauses.values()) == len(old)
        assert all(literal_score(stream,word) == 0 for word in result.words)
        # Score an optimal three-single-request old word on the very same observed quotient.
        # Its residual has 15 variables here; this bounded enumeration is a comparator.
        old_only = numbered_triangle_services(stream, single_request_comparator, lengths=[result.length],
                                               source_type=FiveNeighborSource)
        assert old_only is not None and result.length == 5
        assert (old_only.old_loss,old_only.shared_cost,old_only.costs) == (1,10,(5,5))
        assert all(literal_score(stream,word) == cost for word,cost in zip(old_only.words,old_only.costs,strict=True))
        outputs.append((len(stream),result.length,result.costs,
                        old_only.old_loss,old_only.shared_cost,old_only.costs))
    return verified,index_count,len(raw)//30,len(flips),outputs


def single_request_comparator(clauses):
    source = FiveNeighborSource(clauses)
    singles = [request[0] for request in source.active.values()]
    names = sorted({abs(lit) for row in singles for lit in row})
    if len(names) != 15:
        raise ValueError("this finite comparator expects the fifteen singleton variables of the split tree")
    position = {v:i for i,v in enumerate(names)}
    masks = [(sum(1 << position[v] for v in row if v>0),
              sum(1 << position[-v] for v in row if v<0)) for row in singles]
    full = (1 << len(names))-1
    price,x = min((sum(not ((x&p)|((full^x)&n)) for p,n in masks),x) for x in range(full+1))
    assert price == 1
    word = dict.fromkeys(source.singletons,0)
    word.update({v:x >> i & 1 for v,i in position.items()})
    for j,cell in enumerate(source.cells):
        if j in source.active:
            _,h = min((not true_at(arm[0],word),h) for h,arm in enumerate(cell.arms) if len(arm) == 1)
        else:
            h,_ = cell.best_corner(word)
        for k,v in enumerate(cell.pair):
            word[v] = h >> k & 1
    assert source.cost(word) == 1
    return word


if __name__ == "__main__":
    print("literal active-cell scores and overcharged boundary values",local_truths())
    short, three_counts = checked_template(THREE,3)
    _, four_counts = checked_template(FOUR,4)
    print("certified bounded-degree templates and deletion model bits",three_counts,four_counts)
    print("opposite promises on the same scopes and pointwise old costs",definite_gap(short))
    print("signed parallel-equality controls",parallel_signs())
    printed, measurements = impossible_single_requests(short)
    print("singleton-only and aligned-four representative comparisons",measurements)
    print("all closest repairs at the bad clause, full transfer cutoff and price",nearest_collision(short,printed))
    print("clause-only recovered native words",raw_pair_words(printed))
