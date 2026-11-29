"""Check matching readouts, signed Pfaffian cancellations, old witnesses and both native Gibbs records."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_matching_energy_queries_on_sibling_restrictions import sat
from check_physical_gibbs_categories_in_the_endpoint_names import xor_options
from decoding_one_correlated_batch_of_native_gibbs_means import ternary_field
from equality_of_recoded_physical_measurement_replies import recoded_predicates
from physical_gibbs_categories_in_the_endpoint_names import (
    EndpointPackets, binary_endpoint_probes, fixed_category_cuts, freeze_signs, join_categories, read_endpoint_word,
)
from physical_gibbs_comparisons_on_signed_matching_sources import (
    RecordFrame, WeightedMatchings, attained_categories, checksum, full_domain_categories,
    guarded_three_contact_source, matching_graph, padded_three_contact_source, read_source, report_from_endpoints,
)
from three_gibbs_levels_on_adjacent_sat_restrictions import ACCURACY


def signed_formula(scopes, centers, rng):
    rows = []
    for sites, center in zip(scopes, centers, strict=True):
        for word in range(8):
            if (word ^ center).bit_count() != 1:
                row = [-v if word >> i & 1 else v for i,v in enumerate(sites)]
                rng.shuffle(row)
                rows.append(tuple(row))
    rng.shuffle(rows)
    return tuple(rows)


def vertex_scopes(edges, size):
    return tuple(tuple(e+1 for e,ends in enumerate(edges) if v in ends) for v in range(size))


def words(rows, n):
    bad = [(sum(1 << (abs(v)-1) for v in row), sum(1 << (-v-1) for v in row if v < 0)) for row in rows]
    return {x for x in range(1 << n) if all((x & mask) != corner for mask,corner in bad)}


def matchings(graph):
    def visit(remaining, selected):
        if not remaining:
            yield selected
            return
        first = (remaining & -remaining).bit_length()-1
        for i,(a,b) in enumerate(graph.edges):
            both = (1 << a) | (1 << b)
            if first in (a,b) and both & remaining == both:
                yield from visit(remaining ^ both, selected | (1 << i))
    return tuple(visit((1 << len(graph.incident))-1, 0))


def all_branches(source):
    for bits in product((0,1), repeat=len(source.shared)):
        graph = matching_graph(source, dict(zip(source.shared, bits, strict=True)))
        if graph is not None:
            yield graph, matchings(graph)


K33 = vertex_scopes(tuple(product(range(3), range(3,6))), 6)
K4 = vertex_scopes(tuple(combinations(range(4),2)), 4)
PETERSEN = vertex_scopes(tuple((i,(i+1)%5) for i in range(5)) +
                         tuple((i,i+5) for i in range(5)) +
                         tuple((i+5,5+(i+2)%5) for i in range(5)), 10)


def literal_controls():
    rng = Random(3052201)
    assignments = fibers = witnesses = shared_cases = 0
    for scopes,n,repeats in ((K33,9,8), (K4,8,12), (PETERSEN,15,2),
            (((1,2,3), (2,3,4), (1,4,5)),6,12), (((1,2,3),(1,4,5),(1,6,7)),8,8), ((),4,1)):
        for test in range(repeats):
            centers = [(rng.randrange(8) if test else 0) for _ in scopes]
            rows = signed_formula(scopes, centers, rng)
            source = read_source(rows+rows[:2], n)
            actual = words(rows, n)
            assignments += 1 << n
            projected = {graph.old_word(m) for graph, feasible in all_branches(source) for m in feasible}
            assert actual == projected
            if source.shared:
                shared_cases += 1
                try:
                    attained_categories(source, ((1,),), (1,), 0, rng)
                except ValueError as err:
                    assert 'budget' in str(err)
                else:
                    raise AssertionError("high-contact source accepted without a budget")
            for width in (1,4,9):
                matrix = tuple(rng.getrandbits(n+1) for _ in range(width))
                shift, subset = rng.getrandbits(n+1), rng.getrandbits(width)
                shifted = tuple(row ^ (shift if subset >> j & 1 else 0) for j,row in enumerate(matrix))
                signs = tuple(rng.choice((1,2)) for _ in matrix)
                offset = rng.randrange(3)
                found = attained_categories(source, (matrix,shifted), signs, offset, rng,
                                            rounds=3, shared_budget=len(source.shared))
                for x, answer in zip((matrix,shifted), found, strict=True):
                    assert set(answer) == {checksum(w,n,x,signs,offset) for w in actual}
                    assert all(w in actual and checksum(w,n,x,signs,offset) == j for j,w in answer.items())
                    fibers += 1
                    witnesses += len(answer)
    try:
        read_source(((1,2,3),),3)
    except ValueError:
        pass
    else:
        raise AssertionError("a single disjunction was accepted as exact-one")
    return assignments, fibers, witnesses, shared_cases


def literal_pfaffian(graph, names, weights, field, matrix, signs, offset):
    result = [0,0,0]
    for m in matchings(graph):
        pairs = [ends for i,ends in enumerate(graph.edges) if m >> i & 1]
        crossed = sum(a<c<b<d or c<a<d<b for (a,b),(c,d) in combinations(pairs,2))
        term = 2 if crossed % 2 else 1
        for i,weight in enumerate(weights):
            if m >> i & 1:
                term = field.mul(term, weight)
        j = checksum(graph.old_word(m), names, matrix, signs, offset)
        result[j] = field.add(result[j], term)
    return tuple(result)


def dense_tests():
    rng = Random(73019)
    n = 9
    source = read_source(signed_formula(K33,[0]*6,rng), n)
    matrix = tuple(((1 << (n+1))-1) ^ (1 << i) for i in range(3))
    signs = (1,1,1)
    graph = matching_graph(source, {})
    mask = (1 << len(graph.edges))-1
    field = ternary_field(4)
    filters = graph.filters(matrix, signs, 0)
    actual = words(source.clauses, n)
    w = min(actual)
    directions = {0}
    for x in actual:
        directions |= {v ^ w ^ x for v in directions}
    hull = {v ^ w for v in directions}
    assert (len(actual), len(hull)) == (6,16)
    assert {checksum(x,n,matrix,signs,0) for x in actual} == {1}
    assert {checksum(x,n,matrix,signs,0) for x in hull} == {0,1}
    checks = 0
    for trial in range(512+40):
        weights = ([1+((trial >> i)&1) for i in range(n)] if trial < 512 else
                   [rng.randrange(field.q) for _ in range(n)])
        point = WeightedMatchings(graph, field, weights)
        direct = literal_pfaffian(graph,n,weights,field,matrix,signs,0)
        assert tuple(point.evaluate(mask,f) for f in filters) == direct
        if trial == 0:
            assert direct == (0,0,0)
        if trial == (1 | 1 << 4 | 1 << 8):
            assert direct[1]
        checks += 3
    return checks, source, matrix


def marked_family(count):
    options = xor_options((1,2,3))
    source = freeze_signs(options[0], (options,), {1}, 2)
    base, body = join_categories(source, source)
    inventory = Counter(base.header)
    take = Counter()
    markers = []
    for left, amount in inventory.items():
        if amount != 31 or left[0] >= 0:
            continue
        right, = [other for other, total in inventory.items() if total == 97 and
                  tuple(v>0 for v in left) == tuple(v>0 for v in other)]
        for _ in range(min(30, count-len(markers))):
            markers.append(((left,right),(right,left)))
            take.update((left,right))
    assert len(markers) == count
    header = []
    for row in base.header:
        if take[row]:
            take[row] -= 1
        else:
            header.append(row)
    return EndpointPackets(tuple(header), tuple(markers)+base.packets), body


def original_records(source, matrix):
    rng = Random(125061)
    frame = RecordFrame(9,6,3)
    family, body = marked_family(frame.bits)
    all_one = 1 << 9
    cases = [(source,matrix,0), (source,(matrix[0]^all_one,*matrix[1:]),0),
             (source,tuple(row^all_one for row in matrix),0)]
    # Switching just one port leaves an odd subdivision and no old word.
    empty = read_source(signed_formula(K33,[1,0,0,0,0,0],rng),9)
    cases.append((empty,matrix,0))
    counts, predicted, literal_predicates = [], [], 0
    for decorated in (False, True):
        probes = binary_endpoint_probes(family, decorated)[:frame.bits]
        observed = []
        for old,rows,offset in cases:
            possible = words(old.clauses,9)
            signs = (1,1,1)
            attainable = {checksum(w,9,rows,signs,offset) for w in possible}
            category = min(attainable, default=2)
            broad,narrow = recoded_predicates(old.clauses,9,rows,signs,offset)
            checks = []
            for clause_list in (broad,narrow):
                satisfying = set()
                for w in possible:
                    pins = tuple(((j+1 if w >> j & 1 else -j-1),) for j in range(9))
                    if sat(pins+clause_list):
                        satisfying.add(w)
                    sat.cache_clear()
                checks.append(bool(satisfying))
            assert checks == [category < 2, category == 0]
            literal_predicates += 2
            data = frame.encode(old, rows, signs, offset)
            bits = tuple((data >> j) & 1 for j in range(frame.bits))
            choices = bits+tuple(int(not b) for b in checks)
            native = family.native(choices, decorated)
            # The reader gets only these 107 input bits, not the independently printed predicate choices.
            assert read_endpoint_word(native.row, probes) == data
            estimate, found = report_from_endpoints(native.rows, native.row, probes, frame, rng, rounds=3)
            assert set(found) == attainable and set(found.values()) <= possible
            old_count = len(family.source(choices))
            cuts = fixed_category_cuts(native,old_count,body)
            assert sum(estimate >= cut for cut in cuts) == category
            optimum = F(body*(0,97,128)[category],128*8)
            edits = native.rows >> 32
            lower = (4*len(native.invert)+2*optimum-edits)/native.rows
            upper = (4*len(native.invert)+2*optimum+7*edits+2*(old_count+4*optimum/3)/369+
                     F(old_count,1 << 65))/native.rows
            assert max(abs(estimate-low) for low in (lower,upper)) <= ACCURACY
            observed.append(category)
        counts.append(native.rows)
        predicted.append(observed)
    assert predicted == [[1,0,2,2]]*2
    return counts, predicted, literal_predicates, frame.bits


def torus(side):
    edges = []
    for i,j in product(range(side), repeat=2):
        first = 4*(i*side+j)
        edges += [(first+k,first+(k+1)%4) for k in range(4)]
        edges += [(first,4*((i+1)%side*side+j)+2), (first+1,4*(i*side+(j+1)%side)+3)]
    scopes = vertex_scopes(tuple(edges),4*side*side)
    n = len(edges)
    signs = (1,1,1)
    matrix = tuple((1 << n)-1 ^ (1 << (v-1)) for v in scopes[0])
    rng = Random(850200+side)
    src = read_source(signed_formula(scopes,[0]*len(scopes),rng),n)
    (found,) = attained_categories(src,(matrix,),signs,0,rng,rounds=2)
    assert set(found) == {1}
    return n, len(src.clauses), 1 << (side*side)


def propagate_packet_tables(source, initial):
    """Intersect each literal truth table with all established site pins."""
    pins = dict(initial)
    while True:
        old_size = len(pins)
        for scope in source.packets:
            available = [tuple(flip ^ int(selected == j) for j,(_,flip) in enumerate(scope))
                         for selected in range(3)]
            compatible = [a for a in available if all(i not in pins or a[j] == pins[i]
                                                      for j,(i,_) in enumerate(scope))]
            if not compatible:
                return None
            for j,(i,_) in enumerate(scope):
                if all(a[j] == compatible[0][j] for a in compatible):
                    pins[i] = compatible[0][j]
        if len(pins) == old_size:
            return pins


def cubic_boundary():
    clauses = tuple(tuple(-v if corner >> (v-1) & 1 else v for v in (1,2,3)) for corner in range(8))
    rng = Random(655247)
    small = 0
    for subset in range(1,256):
        rows = tuple(c for j,c in enumerate(clauses) if subset >> j & 1)
        legal = words(rows,3)
        query = ((3,12),(7,8))
        expected = [{checksum(v,3,xx,(1,2),1) for v in legal} for xx in query]
        found = full_domain_categories(rows,3,query,(1,2),1,rng,rounds=4)
        assert [set(a) for a in found] == expected and all(set(a.values()) <= legal for a in found)
        small += len(query)
    decisions = []
    tier_checks = 0
    for base in (clauses[:-1]+(clauses[0],), clauses):
        gadget = guarded_three_contact_source(base,3)
        source = read_source(gadget.clauses,gadget.width)
        frequencies = Counter(i for packet in source.packets for i,_ in packet)
        assert set(frequencies.values()) == {1,3}
        assert len(source.shared) == len(gadget.helpers) == 102
        assert (gadget.width, len(gadget.clauses)) == (231,725)
        queries = gadget.queries()
        names = (1 << gadget.width)-1
        assert all(7*(row[0] & names).bit_count() >= 3*gadget.width for row in queries)
        achieved = [set(),set()]
        for x,active in product(range(8),(0,1)):
            pins = {gadget.guard_copy-1: active}
            pins.update((gadget.copies[j][0]-1,(x >> (j-1)) & 1) for j in (1,2,3))
            completion = propagate_packet_tables(source,pins)
            legal = x in words(base,3) if active else x == 0
            assert (completion is not None) == legal
            tier_checks += 1
            if legal:
                w = gadget.lift(x if active else None)
                assert all(((w >> i) & 1) == bit for i,bit in completion.items())
                assert active or len(completion) == gadget.width
                assert all(any(((w >> (abs(v)-1)) & 1) == (v>0) for v in row) for row in gadget.clauses)
                assert gadget.decode(w) == x
                for answer,query in zip(achieved,queries,strict=True):
                    answer.add(checksum(w,gadget.width,query,(1,),0))
        decisions.append(tuple(min(s) for s in achieved))
    assert decisions == [(1,0),(1,1)]
    return small, tier_checks, decisions


def passive_padding():
    origin = ((1,2,3),)
    results = []
    for blocks in (0,1,2):
        gadget = padded_three_contact_source(origin,3,blocks)
        options = [(x,j) for x in range(8) for j in range(3) if x >> j & 1]
        lifted = set()
        for choices in product(options,repeat=blocks+1):
            old = sum(x << (3*i) for i,(x,_) in enumerate(choices))
            w = gadget.lift(old,selections=[j for _,j in choices])
            assert gadget.decode(w) == old and w >> (gadget.guard_copy-1) & 1
            assert all(any(((w >> (abs(v)-1)) & 1) == (v>0) for v in c) for c in gadget.clauses)
            lifted.add(w)
        assert len(lifted) == 12**(blocks+1) and gadget.lift() not in lifted
        results.append(len(lifted)+1)
    return results


if __name__ == '__main__':
    checks, src, query = dense_tests()
    print("literal filtered Pfaffians and K3,3 six-word / sixteen-word hull", checks)
    print("enumerated raw assignments, queries, verified witnesses, branched sources", literal_controls())
    print("torus raw sites, original rows, guaranteed words", torus(3))
    print("native clause counts, categories, nested predicates, endpoint bits", original_records(src,query))
    print("full-domain queries, guarded pin tests and dense three-contact pairs", cubic_boundary())
    print("verified padded old-word counts including fallback", passive_padding())
