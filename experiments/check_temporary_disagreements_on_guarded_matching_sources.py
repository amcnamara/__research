"""Check literal split graphs, intermediate disagreements, finite penalties, and guarded Gibbs records."""

from collections import Counter
from fractions import Fraction
from functools import cache
from heapq import heappop, heappush
from itertools import combinations, count, product
from random import Random

from alternating_cycle_distance_for_dense_gibbs_checks import (
    all_matching_cycles, alternating_cycles, disjoint_packet_reprint, is_matching, matching_for_word, zero_tree)
from check_certified_dual_distance_on_a_signed_matching_source import extend_xors, literal_score
from check_physical_gibbs_comparisons_on_signed_matching_sources import marked_family, words
from equality_of_recoded_physical_measurement_replies import recoded_predicates
from matching_alias_rank_for_dense_gibbs_measurements import SplitContacts, component_options
from physical_gibbs_categories_in_the_endpoint_names import binary_endpoint_probes, fixed_category_cuts, read_endpoint_word
from physical_gibbs_comparisons_on_signed_matching_sources import (
    MatchingSource, checksum, digit_intervals, exact_one_rows, guarded_three_contact_source, read_source)
from sampler_cut_mixtures import mgg_edges
from temporary_disagreements_on_guarded_matching_sources import (
    GuardedRepairs, alias_cut_from_endpoints, attach_graph, cut_size, expander_for_guard, guard_waypoints,
    minimum_cut_order)
from three_gibbs_levels_on_adjacent_sat_restrictions import ACCURACY


def first_peak(cost, n):
    """Minimax over all one-coordinate histories, including backtracking."""
    best = {0: cost[0]}
    pending = [(cost[0], 0)]
    while pending:
        limit, w = heappop(pending)
        if limit != best[w]:
            continue
        if w == (1 << n)-1:
            return limit
        for i in range(n):
            neighbor = w ^ (1 << i)
            price = max(limit, cost[neighbor])
            if price < best.get(neighbor, float("inf")):
                best[neighbor] = price
                heappush(pending, (price, neighbor))
    raise AssertionError("missing destination on a Boolean cube")


def cut_controls():
    count = states = 0
    hist = Counter()
    for n in range(2, 5):
        possible = tuple(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            edges = tuple(e for j, e in enumerate(possible) if mask >> j & 1)
            sub = tuple((v, n+i) for i, edge in enumerate(edges) for v in edge)
            direct = [cut_size(x, edges) for x in range(1 << n)]
            expanded = [cut_size(w, sub) for w in range(1 << (n+len(edges)))]
            assert direct == [min(expanded[x::1 << n]) for x in range(1 << n)]
            a = first_peak(direct, n)
            assert a == first_peak(expanded, n+len(edges))
            exact, order = minimum_cut_order(n, edges)
            assert exact == a == max(cut_size(sum(1 << i for i in order[:j]), edges) for j in range(n+1))
            hist[a] += 1
            count += 1
            states += len(expanded)
    assert hist[4] == 1
    return count, states, hist


def printed_cut_orders():
    empty = MatchingSource((), 0, (), ())
    cases = []
    for n, edges in ((6, tuple((i,i+1) for i in range(5))),
                     (5, tuple((i,(i+1)%5) for i in range(5))),
                     (4, tuple(combinations(range(4),2))), (2, ((0,1),)*3)):
        printed = disjoint_packet_reprint(empty, added_sites=n, equalities=edges)
        split = SplitContacts.from_source(printed.source)
        graph, _ = split.prepare({})
        ref = matching_for_word(graph, split.equal_extension(printed.lift(0)))
        target = matching_for_word(graph, split.equal_extension(printed.lift((1 << n)-1)))
        cycles, conflicts = alias_cut_from_endpoints(split, graph, ref, target)
        assert set(cycles) == set(all_matching_cycles(graph, ref))
        assert len(cycles) == n+len(edges) and len(conflicts) == 2*len(edges)
        peak, order = minimum_cut_order(len(cycles), conflicts)
        assert peak == minimum_cut_order(n, edges)[0]
        chosen, path_peak = ref, 0
        for i in order:
            chosen ^= cycles[i]
            path_peak = max(path_peak, split.defects(graph.old_word(chosen)).bit_count())
        assert chosen == target and path_peak == peak
        checks = 0
        choices = [ref]
        for cycle in cycles:
            choices.extend(s ^ cycle for s in choices.copy())
        for switched, matching in enumerate(choices):
            assert cut_size(switched,conflicts) == split.defects(graph.old_word(matching)).bit_count()
            checks += 1
        cases.append((n,len(edges),peak,checks))
    return cases


def small_source():
    return read_source(tuple(c for p in ((1, 2, 3), (-1, 4, 5)) for c in exact_one_rows(p)), 5)


def old_disagreements(attachment, raw, packet_ports):
    return sum(((raw >> (attachment.reprint.ports[v][0]-1)) ^ (raw >> port)) & 1
               for packet, ports in zip(attachment.original.packets, packet_ports, strict=True)
               for (v, _), (port, _) in zip(packet, ports, strict=True))


def split_controls():
    old = small_source()
    fixture = attach_graph(old, 0, 3, ((0, 1), (1, 2), (2, 0)))
    source = fixture.reprint.source
    split = SplitContacts.from_source(source)
    graph, _ = split.prepare({})
    ref = matching_for_word(graph, split.equal_extension(fixture.lift(1 | 1 << 3)))
    options = component_options(graph, ref, 8)
    assert sorted(len(o) for _, o in options) == [2]*8+[3, 3]
    tuples, seen_words = set(), set()
    expected_legal = {fixture.lift(w) for w in words(old.clauses, old.variables)}
    legal = set()
    packet_ports, edge_ports = fixture.split_ports(split)
    edge_counts = Counter()
    thermal = Counter()
    u = Fraction(2, 7)
    v = 2*u/(1+u*u)
    for local in product(*(o for _, o in options)):
        matching = sum(local)
        raw = graph.old_word(matching)
        assert raw not in seen_words
        seen_words.add(raw)
        assert literal_score(split.source.clauses, raw, split.source.variables) == 0
        choices = []
        for p in packet_ports:
            truth = [(raw >> i & 1) ^ sign for i, sign in p]
            assert sum(truth) == 1
            choices.append(truth.index(1))
        y = tuple(raw >> a & 1 for a, _ in edge_ports)
        assert all((raw >> a ^ raw >> b) & 1 == 0 for a, b in edge_ports)
        master = raw >> (fixture.reprint.ports[0][0]-1) & 1
        x = fixture.majority(raw)
        key = (*choices, master, x, y)
        assert key not in tuples
        tuples.add(key)
        attached = ((master, x & 1), *((x >> a & 1, x >> b & 1) for a, b in fixture.edges))
        extra = sum((a != proxy)+(b != proxy) for (a, b), proxy in zip(attached, y, strict=True))
        old_j = old_disagreements(fixture, raw, packet_ports)
        j = split.defects(raw).bit_count()
        assert j == old_j + extra
        if not j:
            legal.add(raw % (1 << source.variables))
        thermal[(*choices, master)] += u**j
        edge_counts[(master, x, y)] = extra
    assert legal == expected_legal
    zero_sum = sum(v**cut_size(x, fixture.edges) for x in range(1 << fixture.vertices))
    factor = (1+u*u)**len(fixture.edges)*(1+u)**2*zero_sum/2
    for (first, second, master), mass in thermal.items():
        expected_j = (master != int(first == 0))+(master != int(second != 0))
        assert mass == u**expected_j * factor
    for master in (0, 1):
        for x in range(1 << fixture.vertices):
            actual = sum(u**e for (g, xx, _), e in edge_counts.items() if (g, xx) == (master, x))
            assert actual == (1+u*u)**len(edge_ports) * v**(cut_size(x,fixture.edges)+(master != (x & 1)))
    alternatives = [(e, o) for e, o in options if len(o) == 2]
    assert all(len(alternating_cycles(graph, ref, ref ^ o[0] ^ o[1])) == 1 for _, o in alternatives)
    return len(tuples), len(legal), len(thermal), len(tuples)*len(split.source.clauses)


def defect_encoding_layout(a):
    """Each entry is its literal packet number and the signed update of its output bit."""
    p = a.reprint
    index = {tuple(sorted(i+1 for i,_ in packet)): j for j,packet in enumerate(p.source.packets)}
    def number(scope):
        return index[tuple(sorted(abs(i) for i in scope))]
    last_port = max(v for group in p.ports for v in group)
    tree = zero_tree(p.zeros, count(last_port+1))
    updates = [(number(scope), -scope[0], scope[1], scope[2]) for scope in tree[:-3]]
    leaves = iter(p.zeros)
    for group in p.ports:
        if len(group) > 1:
            for a,b in zip(group,group[1:]+group[:1],strict=True):
                z = next(leaves)
                if b != group[0]:
                    updates.append((number((a,-b,z)), b, a, z))
    starts = tuple(g[0] for g in p.ports)
    anchor = tuple(range(p.source.variables-3,p.source.variables+1))
    return (*p.zeros,*starts,*anchor), updates


def raw_controls():
    rng = Random(239045)
    checked = clauses = 0
    values = []
    for n, edges in [(2, ((0, 1),)), (4, tuple(combinations(range(4), 2))),
                     (9, tuple(mgg_edges(3)))]:
        a = attach_graph(small_source(), 0, n, edges)
        source = a.reprint.source
        degree = max(map(len, a.reprint.ports[small_source().variables:]))
        kept, updates = defect_encoding_layout(a)
        kept_mask = sum(1 << (v-1) for v in kept)
        for step in range(500):
            active = step % 2
            raw = a.lift((1 | 1 << 3) if active else 2)
            if step % 3:
                for _ in range(1+rng.randrange(1+len(a.reprint.zeros)//2)):
                    raw ^= 1 << rng.randrange(source.variables)
            else:
                raw = rng.getrandbits(source.variables)
            failures = {j for j,p in enumerate(source.packets)
                        if sum(((raw >> i) & 1) ^ b for i, b in p) != 1}
            f = len(failures)
            assert f == literal_score(source.clauses, raw, source.variables)
            assert sum(raw >> (z-1) & 1 for z in a.reprint.zeros) <= 2*f
            assert cut_size(a.majority(raw), edges) <= max(2, degree//2)*f
            rebuilt = kept_mask & raw
            for j,output,l,r in updates:
                value = (raw >> (output-1)) & 1 if j in failures else (
                    ((rebuilt >> (l-1)) & 1) + ((rebuilt >> (r-1)) & 1))
                assert value in (0,1)
                rebuilt |= value << (output-1)
            assert rebuilt == raw
            checked += 1
            clauses += len(source.clauses)
        values.append((n, len(source.clauses)))
    return checked, clauses, values


def expander_controls():
    sizes = []
    for side in (2, 3, 4):
        n = side*side
        edges = mgg_edges(side)
        half = [n*n] * (n+1)
        for x in range(1 << n):
            k = x.bit_count()
            cut = cut_size(x, edges)
            assert 40*n*cut >= 37*k*(n-k)
            half[k] = min(half[k], cut)
        sizes.append((n, len(edges), half[n//2]))
    old = small_source()
    a = expander_for_guard(old, 0)
    n = a.vertices
    source = a.reprint.source
    assert n >= max(128, 16*(old.variables+len(old.packets)+1))
    assert len(a.edges) <= 4*n and len(a.reprint.zeros) <= 13*n and len(source.packets) <= 27*n
    assert max(map(len, a.reprint.ports[old.variables:])) <= 9
    assert literal_score(source.clauses, a.lift(2), source.variables) == 0
    # Exact conservative log2 bounds at u=2^-64 and t=2^-256.
    assert Fraction(37, 40)*Fraction(3, 16)*64 - 6 > 5
    entropy = Fraction(4,128) + 1 + Fraction(1,16) + Fraction(26,1024) + Fraction(54,1 << 107)
    assert entropy < Fraction(9,8)
    assert Fraction(37,40)*Fraction(3,16)*32 - entropy > 4
    return sizes, (n, len(a.edges), source.variables, len(source.clauses))


def ungrafted_paths():
    corners = tuple(tuple(-v if x >> (v-1) & 1 else v for v in (1, 2, 3)) for x in range(8))
    paths = moves = literals = 0
    observed = Counter()
    for formula, n in ((corners[:-1]+corners[:1],3), (corners,3),
                        (((-1,-2,-3),(-2,3,-4),(1,-3,4)),4)):
        guard = guarded_three_contact_source(formula,n)
        repairs = GuardedRepairs(guard)
        repairs.representative = cache(repairs.representative)
        for old in words(formula,n):
            eligible = [[i for i,lit in enumerate(row) if (old >> (abs(lit)-1) & 1) == (lit > 0)]
                        for row in formula]
            for picks in product(*eligible):
                waypoints = tuple(guard_waypoints(guard,old,picks))
                assert max(literal_score(guard.clauses,w,guard.width) for w in waypoints) <= 4
                assert max((u ^ v).bit_count() for u,v in zip(waypoints,waypoints[1:])) <= 6
                matched,flips,peak = repairs.path(old,picks)
                assert peak <= 19 and len(flips) <= 16*n+48*len(formula)
                assert set(c.bit_count() for c in flips) <= {4,6}
                for cycle in flips:
                    matched ^= cycle
                    assert is_matching(repairs.graph,matched)
                    if paths % 37 == 0:
                        raw = repairs.graph.old_word(matched)
                        assert not literal_score(repairs.split.source.clauses,raw,repairs.split.source.variables)
                        literals += len(repairs.split.source.clauses)
                final = repairs.graph.old_word(matched)
                assert not repairs.split.defects(final)
                assert repairs.printed.decode(final) == guard.lift(old,selections=picks)
                paths += 1
                moves += len(flips)
                observed[peak] += 1
    return paths,moves,literals,observed


def invariant_controls():
    parent = guarded_three_contact_source(((1,2,3),),3)
    repairs = GuardedRepairs(parent)
    ref, flips, peak = repairs.path(1)
    states, positions = [ref], {ref: 0}
    for flip in flips:
        nxt = states[-1] ^ flip
        if nxt in positions:
            while states[-1] != nxt:
                del positions[states.pop()]
        else:
            positions[nxt] = len(states)
            states.append(nxt)
    u = Fraction(3,4)
    def weight(matching):
        return u**repairs.split.defects(repairs.graph.old_word(matching)).bit_count()
    weights = list(map(weight,states))
    length = len(states)-1
    conductance = [min(a,b)/2 for a,b in zip(weights,weights[1:])]
    times = [Fraction(0)]*len(states)
    for i in reversed(range(length)):
        times[i] = times[i+1]+sum(weights[:i+1])/conductance[i]
    assert times[0] <= length*(length+1)/u**peak
    for i,c in enumerate(conductance):
        assert weights[i] == c*(times[i]-times[i+1]) + (
            conductance[i-1]*(times[i]-times[i-1]) if i else 0)
    rng = Random(1182)
    i = steps = 0
    while i < length:
        j = i + (1 if rng.randrange(2) else -1)
        if j >= 0:
            accept = min(1,weights[j]/weights[i])
            if rng.randrange(accept.denominator) < accept.numerator:
                i = j
        steps += 1
    assert repairs.printed.decode(repairs.graph.old_word(states[i])) == parent.lift(1)

    bits = [repairs.printed.ports[p-1][0]-1 for p in parent.copies[4]]
    guard_options, partner = {}, None
    for edges, options in component_options(repairs.graph,ref,6):
        ds = tuple((ref & edges) ^ o for o in options)
        if len(ds) == 2:
            d = next(d for d in ds if d)
            new = repairs.graph.old_word(ref ^ d) ^ repairs.graph.old_word(ref)
            for j,bit in enumerate(bits):
                if new >> bit & 1:
                    guard_options[j] = (0,d)
        elif partner is None:
            touched = set()
            for d in ds:
                changed = repairs.split.defects(repairs.graph.old_word(ref ^ d))
                touched.update(repairs.split.masters[j] for j in range(len(repairs.split.masters))
                               if changed >> j & 1)
            if sum(bool(touched & {p-1 for p in repairs.printed.ports[g-1]}) for g in parent.copies[4]) == 2:
                partner = tuple(sorted(ds))
    choices = [guard_options[i] for i in range(4)]+[partner]
    weight_at = {}
    for point in product(*(range(len(options)) for options in choices)):
        m = ref
        for j,k in enumerate(point):
            m ^= choices[j][k]
        weight_at[point] = weight(m)
    checked = 0
    for schedule in (((0,1),(1,4),(2,),(0,3,4),(2,3)), ((0,1,2,3,4),),
                     ((4,),(0,),(1,),(2,),(3,),(0,1,4))):
        law = {(0,0,0,0,0): Fraction(1)}
        for block in schedule:
            outside = tuple(i for i in range(5) if i not in block)
            fibers, masses = Counter(), Counter()
            for point,value in weight_at.items():
                key = tuple(point[i] for i in outside)
                fibers[key] += value
                masses[key] += law.get(point,0)
            law = {}
            for point, value in weight_at.items():
                key = tuple(point[i] for i in outside)
                law[point] = masses[key]*value/fibers[key]
            assert sum(law.values()) == 1
            assert sum(v for point,v in law.items() if all(point[:4])) <= (1+u**3)**-4
            checked += len(law)
    return length,round(float(times[0]),3),steps,checked


def guarded_controls():
    corners = tuple(tuple(-v if x >> (v-1) & 1 else v for v in (1, 2, 3)) for x in range(8))
    records = []
    tested = folded_rows = 0
    family, body = marked_family(1)
    for formula in (corners[:-1]+corners[:1], corners):
        guard = guarded_three_contact_source(formula, 3)
        old = read_source(guard.clauses, guard.width)
        a = attach_graph(old, guard.guard_copy-1, 9, mgg_edges(3))
        source = a.reprint.source
        split = SplitContacts.from_source(source)
        graph, _ = split.prepare({})
        ref = matching_for_word(graph, split.equal_extension(a.lift(guard.lift())))
        hist = Counter((len(choices), (choices[0] ^ choices[-1]).bit_count())
                       for _, choices in component_options(graph, ref, 18))
        assert sum(hist.values()) == len(old.packets)+len(old.shared)+a.vertices+len(a.edges)+1
        assert max(length for _, length in hist) <= 18
        legal = [guard.lift()]
        for w in words(formula, 3):
            indices = [[i for i, lit in enumerate(row) if bool(w >> (abs(lit)-1) & 1) == (lit > 0)]
                       for row in formula]
            legal.extend(guard.lift(w, selections=p) for p in product(*indices))
        for mode, (old_row,) in enumerate(guard.queries()):
            query = (a.translate(old_row),)
            nested = recoded_predicates(source.clauses, source.variables, query, (1,), 0)
            categories = set()
            for old_word in legal:
                raw = a.lift(old_word)
                assert a.decode(raw) == old_word and not literal_score(source.clauses, raw, source.variables)
                cat = checksum(raw,source.variables,query,(1,),0)
                assert cat == checksum(old_word,old.variables,(old_row,),(1,),0)
                categories.add(cat)
                # Complete the actual proper nested xor and trit registers.
                n = source.variables
                width, bits = extend_xors(n+1, raw | (cat << n), [(query[0] % (1 << n)) | (1 << n)])
                bits |= (1 << (width+3)) | (1 << (width+6+cat))
                assert [not literal_score(rows,bits,width+9) for rows in nested] == [cat < 2, cat == 0]
                folded_rows += sum(map(len,nested))
                tested += len(source.clauses)
            digit = min(categories)
            choices = (mode, int(digit == 2), int(digit > 0))
            for decorated in (False, True):
                native = family.native(choices, decorated)
                assert read_endpoint_word(native.row, binary_endpoint_probes(family, decorated)[:1]) == mode
                low,high = digit_intervals(native.rows,len(native.invert),sum(native.invert))[digit]
                estimate = (low+high)/2
                assert (high-low)/2 <= ACCURACY
                assert sum(estimate >= cut for cut in fixed_category_cuts(native,len(family.source(choices)),body)) == digit
                records.append((len(legal),mode,digit,native.rows))
    assert [r[2] for r in records] == [1,1,0,0,1,1,1,1]
    return records,tested,folded_rows


if __name__ == "__main__":
    print("unrestricted minimax and fixed-spin cut comparisons", cut_controls(), flush=True)
    print("optimal single-cycle paths from the printed endpoints", printed_cut_orders(), flush=True)
    print("literal split states, legal words, soft old atoms, printed rows", split_controls(), flush=True)
    print("damaged raw words and their charged cuts", raw_controls(), flush=True)
    print("Margulis cuts and complete calibrated input", expander_controls(), flush=True)
    print("ungrafted witness-guided paths, legal moves, literal rows, peaks", ungrafted_paths(), flush=True)
    print("invariant path length, mean and sampled steps, conditional heat-bath states", invariant_controls(), flush=True)
    print("guarded raw words, nested clauses and both physical readouts", guarded_controls(), flush=True)
