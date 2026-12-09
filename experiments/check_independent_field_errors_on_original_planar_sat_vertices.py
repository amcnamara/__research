"""Average normalized noisy frames and replay their original SAT and graph coordinates."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd
from random import Random

import networkx as nx
import numpy as np

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_ordinary_buffered_fiber_on_received_sat_printers import errors_at
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import (
    ENDS, ORNAMENT, edge_minima, local_prices, pairs_selected, sample_parallel,
)
from check_sat_loss_at_five_row_junctions import print_native
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from planar_independent_sets_in_named_buffered_sat_reference_words import (
    independent_set_print, triangle_rich_cubic,
)
from synthesizing_pauli_clause_updates import parity


def single_fields():
    clean = edge_minima(0)
    assert clean == ((-5, 6), (-5, 3), (-5, 3), (-4, 9))
    assert edge_minima(1) == ((-9, 3), (-9, 3), (-7, 3), (-7, 3))
    labels = []
    for field in (0, *(1 << j for j in range(12))):
        table = edge_minima(field)
        for st, (s, t) in enumerate(ENDS):
            prices = local_prices(field, s, t)
            assert table[st] == (min(prices), prices.count(min(prices)))
        diff = tuple(table[st][0] - clean[st][0] + 4 for st in range(4))
        if field:
            assert min(diff[1:3]) == min(diff) == 0
            labels.append(diff)
    print("single interior fields and literal energy checks", labels, 13*4*4096, flush=True)


def weighted_parallel_ground(rates):
    # Normalize each field separately. Factoring out a common multiplicity in
    # each edge affects neither that normalization nor the count of its fields.
    hist = defaultdict(Counter)
    for field in range(4096):
        table = edge_minima(field)
        shift = min(e for e, _ in table)
        scale = gcd(*(m for _, m in table))
        key = tuple((e-shift, m//scale) for e, m in table)
        hist[key][field.bit_count()] += 1
    types = tuple(hist)
    assert len(types) == 64
    priors = []
    for eta in rates:
        a, b = eta.numerator, eta.denominator
        interior = [sum(count*a**h*(b-a)**(12-h) for h, count in hist[key].items())
                    for key in types]
        old = [a**z.bit_count()*(b-a)**(2-z.bit_count()) for z in range(4)]
        assert sum(interior) == b**12 and sum(old) == b*b
        priors.append((interior, old, b**38))
    sums = [Counter() for _ in rates]
    total = [0]*len(rates)
    for i, j, k in combinations_with_replacement(range(64), 3):
        perm = 1 if i == k else 3 if i == j or j == k else 6
        first, second, third = types[i], types[j], types[k]
        base = [first[s][0]+second[s][0]+third[s][0]-s.bit_count() for s in range(4)]
        counts = [first[s][1]*second[s][1]*third[s][1] for s in range(4)]
        weights = [perm*p[i]*p[j]*p[k] for p, _, _ in priors]
        for z in range(4):
            levels = [e-4*(z&s).bit_count() for s, e in enumerate(base)]
            floor = min(levels)
            denom = sum(m for e, m in zip(levels, counts, strict=True) if e == floor)
            empty = counts[0] if levels[0] == floor else 0
            for h, (_, old, _) in enumerate(priors):
                frames = weights[h]*old[z]
                sums[h][denom] += frames*empty
                total[h] += frames
    result = {}
    for eta, (_, _, norm), observed, terms in zip(rates, priors, total, sums, strict=True):
        assert norm == observed
        loss = sum(Fraction(num, den) for den, num in terms.items())/norm
        result[eta] = loss
    thermal = (1 << 38)*grid_weight(COLD_CELL)**107
    assert thermal < Fraction(62,10**248)
    assert abs(float(1-result[Fraction(1,2)])-.777144101339) < 6e-13
    assert result[0] == result[1] == 0
    assert result[Fraction(1,4)] > result[Fraction(1,2)]+2*thermal
    print("38-spin normalized delete-only success", [(str(e), float(1-p)) for e, p in result.items()],
          "thermal error", float(thermal), flush=True)


def cube_double_errors():
    graph = nx.circular_ladder_graph(4)
    n, edges = len(graph), tuple(graph.edges())
    bits = np.arange(1 << n, dtype=np.int64)
    old_sizes = np.array([int(x).bit_count() for x in bits], dtype=np.int64)
    left, right = (sum(1 << v for v in shore) for shore in nx.bipartite.sets(graph))
    contains = ((bits & left) == left) | ((bits & right) == right)
    complemented = ((bits & left) == 0) | ((bits & right) == 0)
    addresses = [2*((bits >> u) & 1) + ((bits >> v) & 1) for u, v in edges]
    clean = np.array(edge_minima(0), dtype=np.int64)
    base = -old_sizes + sum(clean[addr, 0] for addr in addresses)
    mult = np.prod([clean[addr, 1] for addr in addresses], axis=0)
    fields = n+12*len(edges)
    assert fields == 152
    tables = {mask: np.array(edge_minima(mask), dtype=np.int64)
              for mask in range(4096) if mask.bit_count() <= 2}
    assert 9**10*max(int(a[:,1].max()) for a in tables.values())**2*256 < 2**63
    failures = [[], []]
    for count in range(3):
        masses = [Counter(), Counter()]
        all_bad = [0, 0]
        for choice in combinations(range(fields), count):
            levels, ways = base.copy(), mult.copy()
            changed = Counter()
            for site in choice:
                if site < n:
                    levels -= 4*((bits >> site) & 1)
                else:
                    edge, j = divmod(site-n, 12)
                    changed[edge] += 1 << j
            for edge, field in changed.items():
                addr, data = addresses[edge], tables[field]
                levels += data[addr, 0]-clean[addr, 0]
                ways = ways//clean[addr, 1]*data[addr, 1]
            population = np.where(levels == levels.min(), ways, 0)
            den = int(population.sum())
            for d, good in enumerate((contains, complemented)):
                bad = int(population[~good].sum())
                masses[d][den] += bad
                all_bad[d] += int(bad == den)
        for d, totals in enumerate(masses):
            failures[d].append(sum(Fraction(v,k) for k,v in totals.items()))
        print("cube error count / entirely failing frames", count, all_bad, flush=True)
    assert failures == [[0,0,Fraction(124986912,95557)], [0,0,16]]
    print("cube exact ground quadratic coefficients (near zero, near one)",
          [str(row[2]) for row in failures], flush=True)


def mandatory_ring(cells):
    graph = nx.cycle_graph(cells)
    for c in range(cells):
        r = cells+23*c
        graph.add_edges_from(((c,r),(r,r+1),(r,r+2)))
        for i in range(4):
            start = r+3+5*i
            graph.add_edge(r+1+i//2,start)
            graph.add_edges_from((start+a,start+b) for a,b in ORNAMENT)
    return graph


def mandatory_check():
    graph = mandatory_ring(4)
    assert len(graph) == 96 and set(dict(graph.degree).values()) == {3}
    assert nx.is_connected(graph) and nx.check_planarity(graph)[0]
    pendant = graph.subgraph(range(4, 27))
    assert pendant.number_of_edges() == 34
    assert len(pendant)+12*(pendant.number_of_edges()+1) == 443
    best = defaultdict(lambda: -1)
    for pattern in range(8):
        fixed = {4+i for i in range(3) if pattern & (1 << i)}
        if pendant.subgraph(fixed).number_of_edges():
            continue
        forbidden = {4,5,6}.union(*(set(pendant[v]) for v in fixed))
        rest = nx.complement(pendant.subgraph(set(pendant)-forbidden))
        best[pattern] = len(fixed)+max(map(len,nx.find_cliques(rest)), default=0)
    assert dict(best) == {0:8,1:9,2:9,4:9,6:10}
    for boundary in (0,1):
        all_choices = max(size-boundary*(state&1) for state,size in best.items())
        no_roots = max(size-boundary*(state&1) for state,size in best.items() if state < 2)
        assert all_choices == 10 and no_roots == 9-boundary
    print("mandatory ring original vertices, required sites, pendant sizes", len(graph), 8,
          dict(best), flush=True)


def registered_inventory(graph):
    n = len(graph)
    repeats = 2*n+31
    centers = [(n+3*v+1)*30 for v in graph]
    first = set(centers)
    order = centers+[i for i in range(120*n) if i not in first]
    display = {i:t for t,i in enumerate(order,1)}
    blocks = [tuple(display[30*v+j] for j in range(30)) for v in range(4*n)]
    assert [blocks[n+3*v+1][0] for v in graph] == list(range(1,n+1))
    factors = [(u,v,1,repeats) for u,v in graph.edges()]
    for v in graph:
        p,c,d = n+3*v,n+3*v+1,n+3*v+2
        factors.extend(((v,p,0,2*repeats),(c,p,0,1),(c,d,1,1),(d,p,0,1)))
    return blocks,factors


def registered_literal_replay(graph, field, logical, *, original_vertices=2, named_exterior=None):
    """Materialize every original name at registered R and read clauses in column batches."""
    n,repeats = len(graph),2*len(graph)+31
    blocks,factors = registered_inventory(graph)
    rng = Random(193073)
    raw = np.zeros(120*n+1,dtype=np.uint8)
    for v, block in enumerate(blocks):
        parity_bit = (logical >> v if v < n else field >> ((v-n)//3)) & 1
        if named_exterior is None:
            word = rng.getrandbits(30)
            word ^= parity(word)^parity_bit
            raw[list(block)] = [(word >> j)&1 for j in range(30)]
        else:
            raw[list(block)] = [1^((named_exterior >> (site-1))&1) for site in block]
        assert int(np.bitwise_xor.reduce(raw[list(block)])) == parity_bit
    stars = []
    wrong = 0
    for u,v,target,count in factors:
        slots = [name for pair in zip(blocks[u],blocks[v],strict=True) for name in pair]
        wrong += count*int(int(np.bitwise_xor.reduce(raw[slots])) != target)
        if target == 0:
            slots[0] *= -1
        stars.extend([(0,tuple(slots))]*count)
    formula = n+repeats*(graph.number_of_edges()+2*field.bit_count()-logical.bit_count()
                         -4*(logical&field).bit_count()+2*pairs_selected(logical,graph.edges))
    assert wrong == formula and len(stars) == (graph.number_of_edges()+2*n)*repeats+3*n
    rows = np.array(ordinary_rows(stars),dtype=np.int32)
    exterior = raw[np.abs(rows[:,1:])] ^ (rows[:,1:] < 0)
    false_pairs = ~np.any(exterior,axis=1).reshape(-1,30)
    pivots = false_pairs[:,:15].sum(axis=1) > false_pairs[:,15:].sum(axis=1)
    source = np.concatenate((raw,pivots.astype(np.uint8)))
    truth = source[np.abs(rows)] ^ (rows < 0)
    ternary_type = truth @ np.array([1,2,4],dtype=np.uint8)
    plain_cost = int(np.count_nonzero(ternary_type == 0))
    for decorated in (False,True):
        anchor, last, printed = print_native([(1,2,3)],decorated)
        stride = last-anchor
        assignments = []
        for case in range(8):
            word = lift_named_word([(1,2,3)],{i: (case >> (i-1))&1 for i in (1,2,3)},decorated)
            assert word[anchor] == 0
            assignments.append([word[i] for i in range(anchor+1,last+1)])
        physical = np.concatenate((source,[np.uint8(0)],
                                   np.array(assignments,dtype=np.uint8)[ternary_type].ravel()))
        local_base = len(source)+np.arange(len(rows),dtype=np.int64)*stride
        cost = 0
        # Apply the original single-ternary print to every distinct row at
        # its own addresses. Only the anchor and the signed sources are shared.
        for clause in printed[0]:
            empty = np.ones(len(rows),dtype=np.bool_)
            for literal in clause:
                site = abs(literal)
                if site < anchor:
                    named = rows[:,site-1] * (1 if literal > 0 else -1)
                    value = physical[np.abs(named)] ^ (named < 0)
                elif site == anchor:
                    value = physical[len(source)] ^ (literal < 0)
                else:
                    value = physical[local_base+site-anchor] ^ (literal < 0)
                empty &= value == 0
            cost += int(empty.sum())
        assert cost == plain_cost
        assert len(physical)-1 == len(source)+len(rows)*stride
        print("registered native addresses", repeats, decorated, len(stars),
              logical&((1 << original_vertices)-1), wrong,
              len(physical)-1, cost, len(rows)*len(printed[0]), flush=True)
    return plain_cost


def noisy_named_replay():
    old = nx.MultiGraph()
    old.add_edges_from([(0,1)]*3)
    rich, _ = triangle_rich_cubic(old)
    w = grid_weight(COLD_CELL)
    noise = Random(92937)
    field = sum(int(noise.randrange(8)==0) << v for v in rich)
    assert 0 < field.bit_count() < len(rich)
    logical, registered = sample_parallel(field,w**107,Random(29261))
    assert sum(registered) == 1
    print("registered R107 exact conditional draw", field.bit_count(), logical & 3,
          [float(x) for x in registered], flush=True)
    registered_literal_replay(rich,field,logical)
    repeats = 8
    logical, masses = sample_parallel(field,w**repeats,Random(18261))
    assert sum(masses) == 1
    for decorated in (False, True):
        case = independent_set_print(rich,decorated,repeats=repeats,seed=84930+decorated)
        frame = case.frame(field,Random(98230+decorated))
        named = frame
        for v in rich:
            if (parity(named&case.masks[v]) ^ case.offsets[v]) != ((logical >> v) & 1):
                named ^= case.masks[v] & -case.masks[v]
        assert named&case.fiber.pinned == frame&case.fiber.pinned
        assert case.logical(named) == case.logical(named^case.fiber.centers) == logical
        for v in rich:
            for i in range(3):
                node = len(rich)+3*v+i
                assert parity(named&case.masks[node]) ^ case.offsets[node] == ((field >> v)&1)
        expected = len(rich) + repeats*(len(rich.edges)+2*field.bit_count()-logical.bit_count()
                                       -4*(logical&field).bit_count()+2*pairs_selected(logical,rich.edges))
        assert errors_at(case.fiber.records,named).bit_count() == expected
        loss, word = case.native.complete(named)
        assert case.from_physical(word) == named
        assert loss == literal_loss(case.native.printed,word,set(word))
        print("complete R8 original draw", decorated, hex(field), logical&3, expected, loss,
              len(case.native.printed), flush=True)


if __name__ == "__main__":
    single_fields()
    cube_double_errors()
    mandatory_check()
    weighted_parallel_ground(tuple(Fraction(x,16) for x in (0,1,4,8,12,15,16)))
    noisy_named_replay()
