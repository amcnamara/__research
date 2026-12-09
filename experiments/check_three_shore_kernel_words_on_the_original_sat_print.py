"""Compare real, binary, weighted and literal SAT witnesses on the same three-shore source."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

import networkx as nx
import numpy as np
from scipy.optimize import linprog

from check_compact_sat_words_from_four_row_cores import received_trace
from check_every_named_edge_in_matching_profile_determinants import full_weight_join
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import complete_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from compact_incidence_modes import rref
from pair_multiplicities_and_nearest_profiles_on_compact_sat_matchings import (
    compact_multiplicity_word, maximum_pair_support, small_table, tables_for_projection,
)
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, printed_rows, rainbow_word
from three_shore_exact_covers_from_equal_kernel_columns import (
    best_restricted_word, best_subset_on_pair, compact_kernel_word,
    kernel_matching, kernel_signatures, rational_matching,
)
from three_shore_sat_matching_by_independent_color_parities import ranked_matching


PERMUTATIONS = (
    (tuple(range(9)), tuple(range(9))),
    ((0,5,1,6,8,2,7,4,3), (7,8,4,1,0,2,6,3,5)),
    ((6,7,1,8,3,5,4,0,2), (2,7,6,4,5,1,0,3,8)),
)
CELL = tuple((i, a[i], b[i]) for a, b in PERMUTATIONS for i in range(9))
# X and Y may use different edge indices for the same logical option.
PORTS = ((1,3), (12,13), (18,24))


def projection_maxima(triples, a, b):
    """Enumerate endpoint permutations directly in the nine-site cell."""
    by_pair = defaultdict(list)
    for e, row in enumerate(triples):
        by_pair[row[a], row[b]].append(e)
    neighbors = defaultdict(list)
    for x, y in by_pair:
        neighbors[x].append(y)
    candidates = []
    def visit(x, used, pairs, weight):
        if x == len(neighbors):
            candidates.append((weight, tuple(pairs)))
            return
        for y in neighbors[x]:
            if y not in used:
                visit(x+1, used|{y}, pairs+[(x,y)], weight+len(by_pair[x,y]))
    visit(0, set(), [], 0)
    best = max(weight for weight, _ in candidates)
    return by_pair, best, [p for w, p in candidates if w == best]


def all_covers(triples):
    groups = defaultdict(list)
    for e, (x,y,z) in enumerate(triples):
        groups[x].append(e)
    covers = []
    for choice in product(*(groups[x] for x in sorted(groups))):
        if all(len({triples[e][i] for e in choice}) == len(groups) for i in (1,2)):
            covers.append(frozenset(choice))
    return covers


def incumbent_lp(rows, edge_count, objective=None):
    from scipy.sparse import csr_matrix
    eq = csr_matrix((np.ones(sum(map(len, rows))),
                     ([i for i, row in enumerate(rows) for _ in row], [e for row in rows for e in row])),
                    shape=(len(rows), edge_count))
    cost = np.zeros(edge_count) if objective is None else objective
    ans = linprog(cost, A_eq=eq, b_eq=np.ones(len(rows)), bounds=(0,1), method="highs")
    assert ans.success
    integral = np.max(np.abs(ans.x-np.rint(ans.x))) < 1e-8
    return {i for i, x in enumerate(ans.x) if x > 0.5} if integral else None


def seed_checks():
    q = 9
    covers = all_covers(CELL)
    assert set(covers) == {frozenset(range(9*j,9*j+9)) for j in range(3)}
    rows, signatures, dimension = kernel_signatures(CELL, q)
    dense = [[int(e in r) for e in range(27)] for r in rows]
    assert 27-len(rref(dense, 27)[1]) == dimension == 2
    assert len(set(signatures)) == 3
    raw, _ = transformed(printed_rows(q,CELL), Random(101))
    model = RainbowSource(raw)
    immobile = set(e for pair in PORTS for e in pair)
    for (a,b), nmax in zip(combinations(range(3),2), (2,5,8), strict=True):
        by, peak, opts = projection_maxima(CELL,a,b)
        assert len(by) == 24 and peak == 12 and len(opts) == nmax
        assert all(sum(len(by[CELL[e][a],CELL[e][b]]) for e in c) == 11 for c in covers)
        assert all(len(by[CELL[e][a], CELL[e][b]]) == 1 for e in immobile)
        assert any(all((CELL[e][a], CELL[e][b]) not in opt for e in immobile) for opt in opts)
        graph = nx.Graph()
        graph.add_edges_from((v[a], ~v[b]) for e,v in enumerate(CELL) if e not in immobile)
        assert len(graph) == 18 and nx.is_connected(graph)
        table = small_table(CELL, set(range(27)), a, b)
        assert full_weight_join([table], q)[0] == "perfect"
    costs = Counter()
    for a,b in combinations(range(3),2):
        by,peak,opts = projection_maxima(model.triples,a,b)
        for opt in opts:
            support = [e for pair in opt for e in by[pair]]
            cost, chosen = best_subset_on_pair(model,a,b,support)
            assert len(support) == peak == 12
            assert cost == min(model.label_price({e for i,e in enumerate(support) if mask>>i & 1})
                               for mask in range(1 << peak))
            assert literal_score(raw,model.old_word(chosen,pay=False)) == cost
            costs[cost] += 1
    decision, old = compact_kernel_word(raw)
    assert decision.status == "perfect" and literal_score(raw, old) == 0
    assert compact_multiplicity_word(raw)[1] is None and rainbow_word(model.triples,q) is None
    assert ranked_matching(q,model.triples).status == "perfect"
    real, _, _ = kernel_signatures(model.triples,q)
    lp = incumbent_lp(real,27)
    assert lp is not None and literal_score(raw, model.old_word(lp)) == 0
    flow = model.source.robust_word().word
    assert literal_score(raw,flow) == 16
    for decorated in (False, True):
        named = [complete_native(raw, w, decorated) for w in (old,model.old_word(lp),flow)]
        assert [n[2] for n in named] == [0,0,16]
        print("nine-site signed native", decorated, named)
    bad = [(x,y,z) for x,row in enumerate(((0,0,1),(2,2,0),(1,1,2))) for y,z in enumerate(row)]
    assert not all_covers(bad) and kernel_matching(3,bad).status == "infeasible"
    print("three covers, fifteen maximum pairings, 61440 subset prices",sorted(costs.items()),
          "six neutral ports, rational and binary ranks 25")


def arbitrary_arrivals():
    """Every transferred site may receive an independent bit from the other cell."""
    by_z = [[e for e,t in enumerate(CELL) if t[2] == z] for z in range(9)]
    moving = [{pair[s] for pair in PORTS} for s in (0,1)]
    incident = [[{e for e,t in enumerate(CELL) if t[s] == j} for j in range(9)] for s in (0,1)]
    good = []
    for choices in product(*by_z):
        chosen = set(choices)
        feasible = True
        for side in (0,1):
            for edges in incident[side]:
                paid = len((edges-moving[side]) & chosen)
                free = len(edges & moving[side])
                assert free <= 1
                if not paid <= 1 <= paid+free:
                    feasible = False
                    break
            if not feasible:
                break
        if feasible:
            good.append(frozenset(chosen))
    assert set(good) == {frozenset(range(j,j+9)) for j in (0,9,18)}
    for a,b in combinations(range(3),2):
        by = defaultdict(set)
        for e,t in enumerate(CELL):
            by[t[a],t[b]].add(e)
        doubles = [es for es in by.values() if len(es)==2]
        assert all(sum(not es.isdisjoint(chosen) for es in doubles)==2 for chosen in good)
    eta = Fraction(1,2**25)
    for base,floor in ((Fraction(2023,2025),9389442),(Fraction(1349,1350),9380700)):
        price = (27065987806868645-44814046060476615*base**10000)/2**58 - 55*eta-eta**2/(4*(1-eta))
        assert price > Fraction(floor,10**8) > Fraction(3,32)
        print("19683 freely spliced cell words, three good, collision base and full price lower",base,float(price))


def normalized_edge(u, v):
    return (min(u,v), max(u,v))


def triangle_host(base):
    """Triangle-expand a simple cubic graph and retain the external matching for LP controls."""
    nodes = {(v,w):3*i+j for i,v in enumerate(sorted(base)) for j,w in enumerate(sorted(base[v]))}
    graph = nx.Graph()
    for v in base:
        graph.add_edges_from(combinations((nodes[v,w] for w in sorted(base[v])),2))
    external = {normalized_edge(nodes[v,w],nodes[w,v]) for v,w in base.edges}
    graph.add_edges_from(external)
    return graph, external


def two_tree_cover(graph):
    first = {normalized_edge(i,j) for i,j in nx.dfs_edges(graph, source=min(graph))}
    edges = {normalized_edge(i,j) for i,j in graph.edges}
    second = edges-first
    rest = nx.Graph()
    rest.add_nodes_from(graph)
    rest.add_edges_from(second)
    assert nx.is_forest(rest)
    for i,j in sorted(first):
        if not nx.has_path(rest,i,j):
            rest.add_edge(i,j)
            second.add((i,j))
    assert nx.is_tree(rest) and first | second == edges
    return first, second


def joined_cells(graph, *, transfers=None, layers=None):
    """Wire each logical option through one or two neutral input sockets of its cell."""
    assert set(graph) == set(range(len(graph))) and set(dict(graph.degree()).values()) == {3}
    assert nx.is_connected(graph) and not graph.is_multigraph()
    if transfers is None:
        transfers = two_tree_cover(graph)
    rows = [[9*i+z for z in row] for i in range(len(graph)) for row in CELL]
    if layers is None:
        layers = {i: sorted(graph[i]) for i in graph}
    for side, pairs in enumerate(transfers):
        for i,j in pairs:
            left = 27*i+PORTS[layers[i].index(j)][side]
            right = 27*j+PORTS[layers[j].index(i)][side]
            rows[left][side], rows[right][side] = rows[right][side], rows[left][side]
    labels = [normalized_edge(i,layers[i][e//9]) for i in range(len(graph)) for e in range(27)]
    return 9*len(graph), tuple(map(tuple,rows)), labels


def check_exception_prices(triples, selections, k):
    rng = Random(11603)
    for a,b in combinations(range(3),2):
        peak_support = maximum_pair_support(triples,a,b)
        assert len(peak_support) == 12*k
        true_cover = selections[0]
        pairs = {(triples[e][a],triples[e][b]) for e in true_cover}
        covered = {e for e,t in enumerate(triples) if (t[a],t[b]) in pairs}
        assert len(covered) == 11*k and true_cover <= covered
        for support in (peak_support,covered):
            omitted = 12*k-len(support)
            for start in selections:
                all_edges = list(range(len(triples)))
                rng.shuffle(all_edges)
                chosen = set(start)
                for step in range(33):
                    degrees = [Counter(triples[e][s] for e in chosen) for s in range(3)]
                    bad = {x//9 for shore in degrees for x in range(9*k) if shore[x]!=1}
                    budget = omitted+len(chosen-support)
                    assert k-len(bad) <= budget
                    uncovered = 27*k-sum(map(len,degrees))
                    loss = len(chosen)-9*k+uncovered
                    assert 3*loss >= k-budget
                    chosen.symmetric_difference_update((all_edges[step],))


def lifted_case(base, seed, *, native):
    graph, external = triangle_host(base)
    q, triples, logical = joined_cells(graph)
    k = len(graph)
    assert nx.edge_connectivity(graph) == 3
    assert not nx.is_bipartite(graph)
    for a,b in combinations(range(3),2):
        pair_counts = Counter((row[a],row[b]) for row in triples)
        assert Counter(pair_counts.values()) == {1:21*k,2:3*k}
        g = nx.Graph()
        g.add_edges_from((i,~j) for i,j in pair_counts)
        assert nx.is_connected(g)
    before, signatures, dimension = kernel_signatures(triples,q)
    aliases = defaultdict(set)
    for e, tag in zip(logical,signatures,strict=True):
        aliases[e].add(tag)
    assert all(len(group) == 1 for group in aliases.values())
    assert len(set(signatures)) == len(aliases) == 3*k//2 and dimension == k//2+1
    assert not any(max(x)==0 for x in aliases.values())

    # The all-half triangle solution is a vertex: at zero external edges each triangle is fixed.
    twice = [0 if pair in external else 1 for pair in logical]
    assert all(sum(twice[e] for e in row)==2 for row in before)
    chosen = {e for e,pair in enumerate(logical) if pair in external}
    assert all(sum(e in chosen for e in row)==1 for row in before)
    if k == 12 and seed == 226091:
        check_exception_prices(triples, (chosen,set(),set(range(len(triples)))), k)

    raw,_ = transformed(printed_rows(q,triples),Random(seed))
    model = RainbowSource(raw)
    decision, old = compact_kernel_word(raw)
    assert decision.status == "perfect" and literal_score(raw,old) == 0
    assert (decision.dimension,decision.classes,decision.constraints,decision.max_uses) == (k//2+1,3*k//2,k,2)
    rational, real_word = compact_kernel_word(raw, solver=rational_matching)
    assert rational.status == "perfect" and literal_score(raw,real_word) == 0
    assert (rational.dimension,rational.classes,rational.constraints,rational.max_uses) == (k//2,3*k//2,k,2)
    weighted, _, _ = compact_multiplicity_word(raw)
    assert not weighted
    acquired_rows, _, _ = kernel_signatures(model.triples,q)
    lp = incumbent_lp(acquired_rows,len(triples))
    if lp is not None:
        assert literal_score(raw,model.old_word(lp)) == 0
    cycle = rainbow_word(model.triples,q)
    if cycle is not None:
        assert literal_score(raw,model.old_word(cycle[0])) == 0
    previous = ranked_matching(q,model.triples)
    assert previous.status == "rank cap" and previous.rank == 17*k//2
    assert all(tables_for_projection(q,model.triples,a,b) is None for a,b in combinations(range(3),2))
    restricted, approximate = best_restricted_word(raw)
    cost = restricted[0]
    assert cost >= (k+2)//3 and literal_score(raw,approximate) == cost
    flow = model.source.robust_word().word
    raw_loss = literal_score(raw,flow)
    hist = model.source.labels.consensus(model.source.labels.nearest_labels(flow))[0]
    print("joined", k, q, seed, dimension, previous.rank, "cycle/LP",cycle is not None, lp is not None,
          "restricted/flow losses",cost,raw_loss,"flow labels",hist,flush=True)
    if native:
        for decorated in (False,True):
            results = [complete_native(raw,w,decorated) for w in (old,real_word,approximate,flow)]
            assert [r[2] for r in results] == [0,0,cost,raw_loss]
            print("joined direct",k,decorated,results,flush=True)
        print("joined supported",k,received_trace(model.source,Random(129),core_weight=3,
              supplied_old=old,compare_old_words=(real_word,approximate,flow)),flush=True)
    return cycle is not None, lp is not None, raw_loss, hist



def outside_recognized_class():
    q = 18
    rng = Random(704)
    columns = [list(range(q))*2 for _ in range(3)]
    for col in columns:
        rng.shuffle(col)
    triples = [(i,i,i) for i in range(q)]+list(zip(*columns,strict=True))
    raw,_ = transformed(printed_rows(q,triples),Random(101))
    model = RainbowSource(raw)
    binary,_ = compact_kernel_word(raw)
    assert (binary.status,binary.dimension,binary.max_uses) == ("above two uses",3,4)
    assert set(len({(r[a],r[b]) for r in triples}) for a,b in combinations(range(3),2)) == {3*q}
    rows,signatures,d = kernel_signatures(model.triples,q)
    for mask in range(1 << d):
        chosen = {e for e,s in enumerate(signatures) if (s&mask).bit_count()%2==0}
        if all(sum(e in chosen for e in row)==1 for row in rows):
            assert literal_score(raw,model.old_word(chosen)) == 0
            break
    else:
        raise AssertionError("the small full kernel contains no cover")
    print("simple 18-site YES outside the two-use binary chart",binary)


if __name__ == "__main__":
    seed_checks()
    arbitrary_arrivals()
    outside_recognized_class()
    for base in (nx.complete_graph(4), nx.cubical_graph(), nx.circular_ladder_graph(7)):
        cycle,lp,*_ = lifted_case(base,226091,native=len(base)!=8)
        assert not cycle and not lp
    cycle,lp,*_ = lifted_case(nx.complete_graph(4),226090,native=False)
    assert not cycle and lp
