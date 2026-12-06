"""Compare old signed multiplicities after marker erasure and score both majority completions."""

from collections import Counter, defaultdict
from contextlib import ExitStack
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random
from unittest.mock import patch

import merging_differently_trimmed_queries_on_twin_sat_sites as twin_reader
import reading_folded_sat_domains_after_support_erasing_trims as signed_reader
import reading_signed_counts_from_punctured_sat_banks as count_reader
import reading_union_labels_on_punctured_folded_sat_scopes as union_reader

from charged_quartet_cuts_on_expanding_sat_sources import closest_scope_choices, majority_word
from check_matched_last_words_on_two_scope_socket_prints import matched_native_control, matched_native_packet
from check_original_sat_bits_in_repeated_bank_signatures import repeated_tables
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from direct_native_costs_on_pooled_numbered_sat_stars import pool_stars
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from identifying_left_queries_from_opposite_folded_banks import bank_scopes
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from ordered_connected_words_from_weighted_signed_cuts import block_lengths
from reading_binary_low_services_from_supported_triangles import exterior_at_selectors, read_triangle_clauses
from reading_signed_counts_from_punctured_sat_banks import endpoint_weights, maximum_endpoint_mass, occurrence_counts
from recovering_original_clauses_from_repeated_query_evaluations import colored_scope_edges, recover_original
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


def precision_bounds():
    delta = F(1, 2**25)
    errors = []
    for u in range(4, 8):
        d, q = 7**u, 5**u
        c = delta**(3**u)
        rho = delta**2/(64*q*q*d)
        xi = q*(c+2*rho/(1-rho))
        zeta = F(2*q, 1 << (d//7))
        error = d*(xi+2*q*zeta)/delta**2+zeta+2*(8*(c+rho)+c)
        assert error < F(1, 10000)
        errors.append(float(error))
    return errors


def two_domain_graph(*, with_matching_probes=False, with_index_chart=False, both_index_arms=False):
    # Different hidden first holes, the same three frozen seven-corner cubes.
    # An offset in the second and a generator in the third copy separate all noncentral names.
    rng = Random(88211)
    arms = [[set(),set()] for _ in range(5)]
    probes = {}
    matching = {}
    source = {}
    if both_index_arms and not with_index_chart:
        raise ValueError("the second positive-noise arm needs an indexed chart")
    if with_index_chart and not with_matching_probes:
        raise ValueError("the indexed chart includes its fresh matching observations")
    for hole in (0, 7):
        groups = {x:sum(1 << (x+8*a+64*b+512*c) for a,b,c in product(range(1,8), repeat=3))
                  for x in range(8) if x != hole}
        domain = sum(groups.values())
        base = sum(1 << (x+8*a+64*b+512*c) for x in groups for a,b,c in product(range(1,8), repeat=3) if a&1)
        step = sum(1 << (x+8*a+64*b+512*c) for x in groups for a,b,c in product(range(1,8), repeat=3) if b&1)
        assert domain.bit_count() == 7**4
        forced_ones = [sum(v for x,v in groups.items() if x >> j & 1) for j in range(3)]+[base,step]
        if with_index_chart:
            source[hole] = domain, tuple(forced_ones)
        def add(i, side, first, unchanged):
            forced = forced_ones[i] if side else domain ^ forced_ones[i]
            assert not unchanged & forced and unchanged.bit_count() >= 7**3
            second = first ^ domain ^ unchanged
            a, b = min(first, first ^ domain), min(second, second ^ domain)
            edge = (*sorted((a,b)), int((a != first) ^ (b != second)))
            assert a != b
            arms[i][side].add(edge)
            return edge
        cube = [base]
        for generator in [*list(groups.values())[:-1],step]:
            cube += [a ^ generator for a in cube]
        probe = Counter()
        match = [[Counter(),Counter()] for _ in range(3)]
        choices = []
        for j in range(3):
            low = next(x for x in range(1,7) if not x>>j & 1 and x^(1<<j) != 7)
            choices.append({1:low,0:low^(1<<j)})
        for first in cube:
            for x, group in groups.items():
                for j in range(3):
                    side = 1 ^ (x >> j & 1)
                    token = add(j, side, first, group)
                    if with_matching_probes and x == choices[j][side]:
                        match[j][side][token] += 1
            for side in range(2):
                optional = domain ^ step if side else step
                token = add(4, side, first, optional)
                if side == 1:
                    probe[token] += 1
        probes[hole] = probe
        if with_matching_probes:
            matching[hole] = match
        assert len(probe) == 64 and set(probe.values()) == {2}
        for side in range(2):
            add(3, side, 0, domain ^ base if side else base)
        if with_index_chart:
            # Two optional directions and their sum give a genuine four-clique.
            for side in ((1,0) if both_index_arms else (1,)):
                x,y = [v for v in groups if (v & 1) != side][:2]
                for first in (base,base ^ groups[x]):
                    add(0,side,first,groups[x] ^ groups[y])
    names = sorted({v for pair in arms for arm in pair for e in arm for v in e[:2]})
    ids = rng.sample(range(1, 10000), len(names))
    phi = {x:v if rng.randrange(2) else -v for x,v in zip(names, ids, strict=True)}
    flips = [rng.randrange(2) for _ in arms]
    def rename(e):
        x, y = phi[e[0]], phi[e[1]]
        return *sorted((abs(x),abs(y))), e[2] ^ (x<0) ^ (y<0)
    pairs = [tuple(frozenset(map(rename, pair[side ^ f])) for side in (0,1))
             for pair, f in zip(arms, flips, strict=True)]
    _, local = bank_scopes(pairs)
    assert len(local) == 1 and not next(colored_scope_edges(local))[2]
    probes = {h:Counter({rename(e):w for e,w in counts.items()}) for h,counts in probes.items()}
    if with_matching_probes:
        matched = {h:tuple(tuple(Counter({rename(e):w for e,w in arms[side^f].items()}) for side in (0,1))
                           for arms,f in zip(rows,flips[:3],strict=True)) for h,rows in matching.items()}
        result = {abs(v) for v in phi.values()}, pairs, flips, probes, matched
        if with_index_chart:
            return result, source, {abs(v):(mask,int(v<0)) for mask,v in phi.items()}
        return result
    return {abs(v) for v in phi.values()}, pairs, flips, probes


def priced_holes():
    sites, pairs, flips, probes = two_domain_graph()
    assert len(sites) == 257
    trials = 0
    rows = []
    for weights in ((2,1),(1,2)):
        measured = Counter()
        for (hole, probe), w in zip(sorted(probes.items()), weights, strict=True):
            for e, multiplicity in probe.items():
                measured[e] += F(w*multiplicity, 3*128)
        assert sum(measured.values()) == 1
        price = endpoint_weights(measured)
        missing = []
        for z in range(8):
            choice = [z >> j & 1 for j in range(3)]+[1,1]
            active = set().union(*(arm[b ^ g] for arm,b,g in zip(pairs,choice,flips,strict=True)))
            read = maximum_endpoint_mass(sites, active, price, 1)
            wanted = F(dict(zip((0,7),weights)).get(z,0),3)
            assert 1-read == wanted
            if wanted:
                missing.append(3*(1-read))
                assert maximum_endpoint_mass(sites, active, price, 0) == 0
            trials += 1
        rows.append(tuple(missing))
    return trials, len(sites), len(set().union(*(p.keys() for p in probes.values()))), rows


def majority_rules(t, swap):
    if t < 3 or t%3:
        raise ValueError("a positive multiple of three groups is required")
    pure = [tuple(range(t*j+i,t*j+i+3)) for j in range(3) for i in range(0,t,3)]
    source = [(sites,(0,)*(1 if swap else 3)) for sites in pure]
    for i in range(t):
        source.append(((i,t+i,2*t+i), (3,)*(3 if swap else 1)))
    for i in range(t):
        source.append((((i+1)%t,t+(i+2)%t,2*t+i), (3,)))
    return source


def measured_unmarked_source(t, swap):
    rules = majority_rules(t, swap)
    n, relations, union, _, tables = repeated_tables(rules, copies=2)
    # Condition a true right record on the pair (zero, its forced mask) with no optional flips.
    # At either orientation the chosen unordered relative-parity token has two possible first
    # masks. Its common normalizer is independent of the right question.
    rng = Random(73841)
    e = F(1, 2**25)
    per_bank = defaultdict(lambda:[Counter(),Counter()])
    allocations = []
    for w, ((indices,_), (scopes, lookup)) in enumerate(zip(relations,tables,strict=True)):
        rows = sorted(lookup)
        full = (1 << len(rows))-1
        assert len(rows) == 49 and len(union[w]) == len(rows)
        masses = len(scopes[0][1])*len(scopes[1][1])
        names = {0:(w+1)*10000}
        mask_gauge = {0:rng.randrange(2)}
        for position, q in enumerate(indices):
            ones = sum((label[position] << j) for j,label in enumerate(rows))
            for side in (0,1):
                forced = ones if side else full ^ ones
                canonical = min(forced, full ^ forced)
                site = names.setdefault(canonical,(w+1)*10000+len(names))
                gauge = mask_gauge.setdefault(canonical,rng.randrange(2))
                token = (names[0], site, int(canonical!=forced) ^ gauge ^ mask_gauge[0])
                per_bank[q][side][token] += masses*(1-e)**(49-forced.bit_count())
        allocations.append(frozenset(names.values()))
    laws, orientations = {}, {}
    for q, arms in per_bank.items():
        support = tuple(map(frozenset, arms))
        distribution = []
        for arm in arms:
            total = sum(arm.values())
            distribution.append({token:m/total for token,m in arm.items()})
        distribution = tuple(distribution)
        assert support not in orientations and support[::-1] not in orientations
        for forward in (True,False):
            key = support if forward else support[::-1]
            laws[key] = distribution if forward else distribution[::-1]
            orientations[key] = q, int(not forward)
    banks, scopes = bank_scopes(laws)
    assert all(not marks for _,_,marks in colored_scope_edges(scopes))
    sector = {sites:i for i,sites in enumerate(allocations)}
    relabeled, merged, received_tables = [], [], []
    for sites, indices, _ in scopes:
        w = sector[frozenset(sites)]
        old_ids, _ = relations[w]
        raw_scopes, lookup = tables[w]
        names = [orientations[tuple(map(frozenset,banks[i]))] for i in indices]
        columns = [(old_ids.index(q), phase) for q,phase in names]
        back = {tuple(label[k] ^ bit for k,bit in columns):xy for label,xy in lookup.items()}
        relabeled.append((indices,dict.fromkeys(back)))
        merged.append(set(back))
        received_tables.append((raw_scopes,back))
    original = recover_original(relabeled,merged)
    occurrences = occurrence_counts(original,laws,relabeled,merged,max_removed=0)
    assert sum(occurrences.values()) == 2*5*t and len(occurrences) == 2*3*t
    spelling = {}
    for axes,(scope_pair,lookup) in zip(original.local_axes,received_tables,strict=True):
        for i,literal in axes:
            matches = []
            for j,(scope,_) in enumerate(scope_pair):
                for bit,site in enumerate(scope):
                    phases = {label[i] ^ (literal<0) ^ (xy[j] >> bit & 1) for label,xy in lookup.items()}
                    if len(phases) == 1:
                        matches.append((1+j*n+site,phases.pop()))
            assert len(matches) == 1 and spelling.setdefault(abs(literal),matches[0]) == matches[0]
    decoded = Counter()
    for clause,m in occurrences.items():
        row = tuple(sorted(((-1 if (v<0) ^ spelling[abs(v)][1] else 1)*spelling[abs(v)][0] for v in clause),
                           key=abs))
        decoded[row] += m
    expected_counts = Counter(tuple((-1 if h >> i & 1 else 1)*(1+copy*n+v) for i,v in enumerate(s))
                              for s,holes in rules for h in holes for copy in range(2))
    assert decoded == expected_counts
    weighted = majority_word(occurrences.elements())
    distinct = majority_word(original.clauses)
    labels = {}
    old_distinct = {i:int(i>=2*t) for i in range(n)}
    for a,b,(selection,lookup) in zip(closest_scope_choices(original,relabeled,weighted),
            closest_scope_choices(original,relabeled,distinct),received_tables,strict=True):
        scopes_here = tuple(s for s,_ in selection)
        labels[scopes_here] = lookup[a],lookup[b]
        for j,(scope,holes) in enumerate(selection):
            x = sum(old_distinct[v] << k for k,v in enumerate(scope))
            assert (lookup[b][j] ^ x).bit_count() == (x in holes)
            if not swap:
                assert lookup[a][j] == 7
    costs = tuple(literal_score(occurrences.elements(),x) for x in (weighted,distinct))
    expected = (4*t//3, 4*t//3) if swap else (0, 4*t)
    assert costs == expected
    sizes = len(banks),len(scopes),sum(map(len,merged))
    return rules,(sizes,weighted,old_distinct,labels),costs


def four_copy_cylinders(rules, inverse):
    packet = matched_native_packet(rules, inverse)
    holes = {scope:vs[0] for scope, vs in rules}
    frozen = tuple(a+8*b for a,b in product(range(1,8),repeat=2))
    # Disjoint 64-entry blocks make this an integer order-preserving embedding of the
    # moving mask algebra, so both canonical complement signs are preserved.
    factor = sum(1 << (64*j) for j in frozen)
    checked = set()
    for _, a, b in packet.rows:
        roles = []
        for v in (a,b):
            scopes, mask, flip = packet.evaluations[abs(v)]
            left, right = scopes
            d = sum(1 << (x+8*y) for x,y in product(range(8), repeat=2)
                    if x != holes[left] and y != holes[right])
            assert mask == min(mask,d^mask)
            assert mask*factor == min(mask*factor,(d*factor)^(mask*factor))
            roles.append((scopes,mask ^ (d if flip ^ (v<0) else 0)))
        (scopes,a_mask),(other,b_mask) = roles
        assert scopes == other
        key = scopes,a_mask,b_mask
        if key in checked:
            continue
        checked.add(key)
        forced = a_mask ^ b_mask
        assert forced*factor == (a_mask*factor) ^ (b_mask*factor)
        assert ((d ^ forced)*factor).bit_count() >= 3*7**3
        for x,y in inverse[3][scopes]:
            point = x+8*y
            for j in frozen:
                assert a_mask >> point & 1 == (a_mask*factor) >> (64*j+point) & 1
                assert b_mask >> point & 1 == (b_mask*factor) >> (64*j+point) & 1
    return len(checked)


def raw_triangle_read(printed):
    """Recover occurrence triangles and both majority words using only the received clauses."""
    record, decorated = record_from_native(printed)
    rows = record.rows
    stars = {star.pivot:rows[30*i:30*(i+1)] for i,star in enumerate(record.stars)}
    identity = {abs(v):abs(v) for row in printed for v in row}
    names = {abs(v) for _,a,b in rows for v in (a,b)}
    best = None
    for length, quotient in full_block_quotients(record,block_lengths(len(stars))):
        try:
            factors = pool_stars(((s,1) for s in stars.values()),quotient.coordinates)
            clauses, components = read_triangle_clauses(factors)
        except ValueError:
            continue
        degree = Counter(abs(v) for c in clauses.elements() for v in c)
        if set(degree.values()) != {5}:
            continue
        scores = []
        for rule in (clauses.elements(),clauses):
            selectors = majority_word(rule)
            old = literal_score(clauses.elements(),selectors)
            values, price = exterior_at_selectors(components,selectors)
            values = {v:values[q] ^ flip for v in names for q,flip in [quotient.coordinates[v]]}
            costs = []
            for orientation in (0,1):
                word,cost = complete_literal_word(printed,rows,decorated,identity,stars,
                                                  {v:b^orientation for v,b in values.items()})
                assert literal_score(printed,word) == cost
                costs.append(cost)
            scores.append((old,price,tuple(costs)))
        entry = max(scores[0][-1]), length, len(clauses), sum(clauses.values()), scores
        if best is None or entry[:2] < best[:2]:
            best = entry
        if not best[0]:
            break
    if best is None:
        raise ValueError("no complete degree-five occurrence-triangle hypothesis")
    return best[1:]


def traced_public_read(printed):
    """Observe independent call counts on the exact input stream being rescored."""
    stages = ((union_reader,"named_two_sat"),(signed_reader,"remove_indices"),(signed_reader,"match_signed_links"),
              (twin_reader,"oriented_alias_classes"),(count_reader,"oriented_alias_classes"),(count_reader,"occurrence_counts"))
    with ExitStack() as stack:
        counters = [stack.enter_context(patch.object(module,name,wraps=getattr(module,name)))
                    for module,name in stages]
        word, cost = count_reader.occurrence_weighted_numbered_word(printed,4)
        assert cost == literal_score(printed,word)
        return cost,tuple(c.call_count for c in counters)


def raw_triangle_fixture():
    rules = majority_rules(3,False)
    clauses = [tuple((-1 if h >> j & 1 else 1)*(1+v) for j,v in enumerate(s))
               for s,holes in rules for h in holes]
    inventory, checked, indices = triangle_inventory(clauses,3726)
    lift = SocketLift(inventory,32,64,Random(181),by_sign=True)
    rows = ordinary_rows(tuple(lift.materialize()))
    rng = Random(61577)
    switches = {v for v in sorted({abs(i) for row in rows for i in row}) if rng.randrange(2)}
    raw = [tuple(-v if abs(v) in switches else v for v in row) for row in rows]
    report = []
    for decorated in (False, True):
        _,_,blocks = print_native(raw,decorated)
        printed = [tuple(reversed(row)) for block in blocks for row in block]
        del blocks
        rng.shuffle(printed)
        result = raw_triangle_read(printed)
        assert result[1:3] == (9,15) and result[3][0] == (0,0,(0,0))
        assert result[3][1] == (6,384,(128,128))
        public = traced_public_read(printed)
        assert public == (1327,(2,24,0,0,0,0))
        report.append((len(printed),result,public))
    return checked,indices,report


def cold_bound():
    distribution = [F(comb(15,j)*3**(15-j),4**15) for j in range(16)]
    mu = sum(sum(distribution[j:])**2 for j in range(1,16))
    error = F(1,2**40)
    h = 3*error + 5*error/(1-error)
    threshold = (mu - 915*h - F(45,16)/(1-error))*F(2,15)-F(1,2**25)
    assert F(71,75)**270 < threshold**2 <= F(71,75)**269
    value = (1-error)*(mu-915*h-F(15,2)*(F(1,2**25)+F(71,75)**140))
    assert value > F(28136,10000)
    return float(mu),270,float(value)


if __name__ == "__main__":
    print("uniform signed mass bounds",precision_bounds())
    print("two hidden count choices, tested holes, masks, probe edges and counts",priced_holes())
    for swap in (False,True):
        rules,inverse,costs = measured_unmarked_source(6,swap)
        print("same signed support; banks, scopes, labels and measured old costs",swap,inverse[0],costs)
        if not swap:
            traces = []
            def observe(printed):
                traces.append(traced_public_read(printed))
            print("occurrence-weighted and distinct lifts on identical native rows",
                  matched_native_control(rules,inverse,inspect_print=observe))
            assert traces == [(0,(1,0,0,0,0,0))]*2
            print("public weighted reader scores and calls on both same streams",traces)
            print("two full four-copy complementary record orientations",four_copy_cylinders(rules,inverse))
    print("raw occurrence-triangle entry, old and microscopic scores",raw_triangle_fixture())
    print("binomial cost, threshold copy count, lower bound at 280",cold_bound())
