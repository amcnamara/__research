"""Independent signed integrations, literal-majority tests and fixed-pivot lower bounds."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

import networkx as nx

from bank_conflicts_on_received_numbered_sat_stars import numbered_bank_pair
from check_sat_loss_at_five_row_junctions import print_native
from complete_graphs_on_two_folded_negative_sat_clauses import EDGES, POSITIONS, clique_packet, old_host_and_pair_words
from completing_returned_sat_banks_on_weighted_pair_blocks import numbered_block_completions, price_fixed_banks
from gaussian_witnesses_on_signed_ordinary_triples import loss
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import lift_literal_word
from retained_folded_cycles_with_incompatible_sat_banks import three_bank_trap


def pin_groups(source, coordinates):
    """Read required parities and their physical multiplicities directly from signed literals."""
    members = defaultdict(list)
    for j, star in enumerate(source.stars):
        rows = [[], []]
        for p, a, b in source.rows[30*j:30*j+30]:
            u, gu = coordinates[abs(a)]
            v, gv = coordinates[abs(b)]
            rows[p < 0].append((min(u,v), max(u,v), (1+gu+gv+(a<0)+(b<0)) % 2))
        signature = tuple(tuple(sorted(side)) for side in rows)
        members[signature].append(star.pivot)
    return [(signature, members[signature]) for signature in sorted(members)]


def integrate(groups, choices):
    """Contract signed equalities, with the smallest site in each component set to zero."""
    parents = {}
    offsets = {}

    def locate(v):
        parents.setdefault(v, v)
        path = []
        while v != parents[v]:
            path.append(v)
            v = parents[v]
        offset = 0
        for site in reversed(path):
            offset ^= offsets[site]
            parents[site], offsets[site] = v, offset
        return v, offset

    for (signature, _), bank in zip(groups, choices, strict=True):
        for a, b, bit in signature[bank]:
            u, left = locate(a)
            v, right = locate(b)
            difference = left ^ right ^ bit
            if u == v:
                if difference:
                    return None
            else:
                low, high = sorted((u,v))
                parents[high], offsets[high] = low, difference
    return {v: locate(v)[1] for v in parents}


def literal_pair(printed, source, decorated, coordinates, groups, choices):
    chart = integrate(groups, choices)
    assert chart is not None
    pivots = {p: bit for (_, members), bit in zip(groups, choices, strict=True) for p in members}
    exterior = {abs(v) for row in source.rows for v in row[1:]}
    physical = {abs(v): abs(v) for row in printed for v in row}
    words = []
    for flip in (0, 1):
        raw = pivots.copy()
        for v in exterior:
            t, g = coordinates[v]
            raw[v] = chart.get(t, 0) ^ g ^ flip
        assert loss(source.rows, raw) == 0
        full, cost = lift_literal_word(printed, source.rows, decorated, physical, raw, 0)
        assert set(full) == set(physical) and cost == loss(printed, full) == 0
        words.append(full)
    return words


def first_jump_cost(rows, words):
    cost = 0
    for row in rows:
        patterns = [tuple(w[abs(lit)] ^ (lit<0) for lit in row) for w in words]
        median = sorted(pattern.index(1) for pattern in patterns)[1]
        cost += sum(pattern[median] for pattern in patterns) < 2
    return cost


def check_local_majority():
    checks = extra = 0
    for signs in product((1,-1), repeat=3):
        raw = (tuple((i+1)*s for i,s in enumerate(signs)),)
        for decorated in (False,True):
            _,last,blocks = print_native(raw,decorated)
            physical = {v:v for v in range(1,last+1)}
            printed = blocks[0]
            lifts = []
            for bits in product((0,1),repeat=3):
                w = dict(zip(range(1,4),bits))
                if loss(raw,w) == 0:
                    lifts.append(lift_literal_word(printed,raw,decorated,physical,w,0)[0])
            for words in product(lifts,repeat=3):
                vote = {v:int(sum(w[v] for w in words)>=2) for v in physical}
                c = loss(printed,vote)
                assert c == first_jump_cost(raw,words) and c <= 1
                extra += c > loss(raw,vote)
                checks += 1
    e = Fraction(1, 2**25)
    bound = 30*(1+e)*(Fraction(7,75)+2*e)/(1-2*(e+2*e))
    assert bound < Fraction(2801,1000) < Fraction(45,16)
    return checks, extra, float(bound)


def marker_and_cycle_counts():
    tuples = 0
    for u in range(1,6):
        for hits in product(range(8),repeat=u):
            seen = 0
            for h in hits:
                seen |= h
            marked = sum(h.bit_count()-(h==7) for h in hits)
            assert marked >= 2*int(seen.bit_count()>=2)
            tuples += 1
    cycles = {tuple(sorted(EDGES.index(tuple(sorted((p[i-1],p[i]))))
                           for i in range(len(p))))
              for length in (3,5) for p in permutations(range(5),length)}
    assert len(cycles)==22
    for cycle in cycles:
        assert any(len({POSITIONS[e][axis] for e in cycle})==3 for axis in (0,1))
    return tuples, len(cycles)


def unguarded_triples(groups):
    graph = nx.Graph()
    owners = defaultdict(set)
    for j,(signature,_) in enumerate(groups):
        for a,b,_ in signature[0]:
            graph.add_edge(a,b)
            owners[a,b].add(j)
    triples = set()
    for block in nx.biconnected_component_edges(graph):
        edges = [tuple(sorted(edge)) for edge in block]
        if len(edges) == 3:
            ids = set.union(*(owners[e] for e in edges))
            assert len(ids) == 3
            triples.add(tuple(sorted(ids)))
    return triples


def received_trap(cells, switched):
    _, raw = three_bank_trap(cells, heavy=4, copies=2)
    exterior = sorted({abs(v) for row in raw for v in row[1:]})
    rng = Random(45497)
    switches = {v for v in exterior if rng.getrandbits(1)} if switched else set()
    results = []
    for decorated in (False, True):
        printed = [tuple(-x if abs(x) in switches else x for x in row)
                   for block in print_native(raw,decorated)[2] for row in block]
        Random(9947).shuffle(printed)
        source, flag = record_from_native(printed)
        assert flag == decorated
        q = next(full_block_quotients(source,(2,)))[1]
        groups = pin_groups(source,q.coordinates)
        triples = unguarded_triples(groups)
        assert len(triples)==cells and integrate(groups,[0]*len(groups)) is None
        choices = [tuple(int(any(t[j] == p for t in triples)) for p in range(len(groups))) for j in range(3)]
        assert all(sum(bits)<=1 for bits in zip(*choices, strict=True))
        pairs = [literal_pair(printed,source,decorated,q.coordinates,groups,bits) for bits in choices]
        majority_costs = []
        for words in zip(*pairs, strict=True):
            vote = {v:int(sum(w[v] for w in words)>=2) for v in words[0]}
            value = loss(printed,vote)
            assert value == first_jump_cost(source.rows,words)
            majority_costs.append(value)
        old = numbered_bank_pair(printed)
        assert tuple(loss(printed,w) for w in old.words) == old.costs
        fixed = next(numbered_block_completions(printed,lengths=(2,)))
        if old.fit is not None and old.length == fixed.length:
            assert old.fit.orientation == fixed.orientation
        assert set(fixed.pivots.values()) == {0}
        assert fixed.price.discarded_weight == fixed.price.cost == 60*cells
        assert fixed.price.largest_selector_count == 3
        assert all(all(w[p] == b for p,b in fixed.pivots.items()) for w in fixed.words)
        assert tuple(loss(printed,w) for w in fixed.words) == fixed.costs == (30*cells,)*2
        if not switched:
            assert old.length == fixed.length and sum(old.fit.orientation.values()) == 0
            assert tuple(majority_costs) == old.costs == (120*cells,)*2
        results.append((len(printed),len(switches),tuple(majority_costs),old.length,old.costs,fixed.costs))
    return results


def clique_test(n):
    packet = clique_packet(four=int(n==4),five=int(n==5))
    raw = packet.rows
    results = []
    for decorated in (False,True):
        printed = [r for block in print_native(raw,decorated)[2] for r in block]
        Random(61169).shuffle(printed)
        source, flag = record_from_native(printed)
        q = next(full_block_quotients(source,(2,)))[1]
        groups = pin_groups(source,q.coordinates)
        assert len(groups) == n*(n-1)//2
        feasible = [bits for bits in product((0,1),repeat=len(groups)) if integrate(groups,bits) is not None]
        for i,j in combinations(range(len(groups)),2):
            assert len({(bits[i],bits[j]) for bits in feasible}) == 4
        max_zeros = max(bits.count(0) for bits in feasible)
        assert max_zeros == n*n//4
        if n==4:
            three = next(ws for ws in combinations(feasible,3) if all(sum(t)<=1 for t in zip(*ws)))
            for bits in three:
                literal_pair(printed,source,flag,q.coordinates,groups,bits)
        else:
            assert 3*(len(groups)-max_zeros) > len(groups)
            literal_pair(printed,source,flag,q.coordinates,groups,[1]*len(groups))
            _, old_pair_points = old_host_and_pair_words()
            physical = {abs(v):abs(v) for row in printed for v in row}
            for point in set(old_pair_points.values()):
                for flip in (0,1):
                    honest = packet.honest_word(point,flip)
                    assert loss(source.rows,honest) == 0
                    full, cost = lift_literal_word(printed,source.rows,flag,physical,honest,0)
                    assert set(full) == set(physical) and loss(printed,full) == cost == 0
        fixed = next(numbered_block_completions(printed,lengths=(2,),exact=True))
        assert set(fixed.pivots.values()) == {0} and fixed.price.exact
        assert fixed.costs == (30*(len(groups)-max_zeros),)*2
        assert tuple(loss(printed,w) for w in fixed.words) == fixed.costs
        assert (16*min(fixed.costs)<45*len(source.stars)) == (n==4)
        results.append((len(printed),len(feasible),max_zeros,packet.checks,fixed.costs))
    return results


def strict_radius(four, five):
    packet = clique_packet(four=four,five=five)
    # The raw ternary incidence is connected before the common native anchor is added.
    raw_graph = nx.Graph()
    for p,a,b in packet.rows:
        raw_graph.add_edges_from(((abs(p),abs(a)),(abs(p),abs(b))))
    assert nx.is_connected(raw_graph)
    results = []
    for decorated in (False, True):
        printed = [r for block in print_native(packet.rows,decorated)[2] for r in block]
        Random(61169).shuffle(printed)
        fixed = next(numbered_block_completions(printed,lengths=(2,),exact=True))
        p = len(fixed.pivots)
        d = 4*(2*four+4*five)
        assert p == 4*(6*four+10*five) and fixed.price.exact
        assert set(fixed.pivots.values()) == {0} and fixed.price.cost == 15*d
        assert tuple(loss(printed,w) for w in fixed.words) == fixed.costs == (15*d//2,)*2
        assert (8*d < 3*p) == (four > five) == (16*max(fixed.costs)<45*p)
        results.append((len(printed),p,d,fixed.costs,Fraction(45*p,16)))
    return results


def random_weighted_blocks():
    """Plant three full witnesses on overlapping selector groups and compare with brute force."""
    rng = Random(85763)
    words = 0
    for size in range(4,10):
        for _ in range(20):
            witness = [[rng.randrange(2) for _ in range(size)] for _ in range(3)]
            factors = {}
            for p in range(1,8):
                i,j = (p+1)%3, (p+2)%3
                sites = rng.sample(range(size),size)
                for a,b in zip(sites[::2],sites[1::2]):
                    bit = witness[i][a] ^ witness[i][b]
                    if bit == witness[j][a] ^ witness[j][b]:
                        a,b = sorted((a,b))
                        factors[-p,a+1,b+1] = 0, 1^bit, rng.randint(1,12)
            if not factors:
                continue
            orientation = {p:0 for p in range(1,8)}
            cheap = price_fixed_banks(factors,orientation)
            exact = price_fixed_banks(factors,orientation,exact_limit=size)
            def cost(x):
                return sum(w for (_,a,b),(_,bad,w) in factors.items() if x[a-1] ^ x[b-1] == bad)
            optimum = min(cost(x) for x in product((0,1),repeat=size))
            assert exact.exact and exact.cost == optimum <= cheap.cost <= cheap.discarded_weight
            assert sum(cost(x) for x in witness) <= cheap.active_weight and 3*optimum <= cheap.active_weight
            words += 1<<size
    return words


if __name__ == "__main__":
    print("Median first-true native cost and full-inventory bound",check_local_majority())
    print("Marked-site tuple inequalities and two-axis K5 odd cycles",marker_and_cycle_counts())
    print("Weighted block costs against enumerated exterior words",random_weighted_blocks())
    for k in (2,4):
        for switched in (False,True):
            print("Three global extensions, their literal majority, old reader and fixed-bank repair",
                  k,switched,received_trap(k,switched))
    old, pairs = old_host_and_pair_words()
    assert len(old)==25 and len(pairs)==45
    print("Honest whole-source positive pair extensions and distinct old evaluations",len(pairs),len(set(pairs.values())))
    for n in (4,5):
        print("All feasible selector assignments and exact fixed-bank native price",n,clique_test(n))
    for weights in ((2,1),(1,1),(1,2)):
        print("Exact optimum below, at and above the physical selector radius",weights,strict_radius(*weights))
