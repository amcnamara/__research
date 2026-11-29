"""Verify the actual original clause losses and affine words used by the tolerant trit test."""

from itertools import combinations, product
from math import comb
from random import Random

from alternating_cycle_distance_for_dense_gibbs_checks import is_matching, matching_for_word
from binding_alias_errors_with_one_physical_trit import CompactBudget, TritQuery
from check_binding_alias_errors_with_one_physical_trit import complete_predicate
from check_certified_dual_distance_on_a_signed_matching_source import literal_score
from check_physical_gibbs_comparisons_on_signed_matching_sources import marked_family
from check_rounding_partly_active_guarded_matchings import corners
from guard_checks_for_original_clause_passage import ChainPassageWords, PassageChecks, unique_chain
from matching_alias_rank_for_dense_gibbs_measurements import component_options
from physical_gibbs_categories_in_the_endpoint_names import (
    binary_endpoint_probes, fixed_category_cuts, read_endpoint_word)
from physical_gibbs_comparisons_on_signed_matching_sources import digit_intervals, guarded_three_contact_source
from rounding_partly_active_guarded_matchings import GuardDecoder, flat_no_formula
from three_gibbs_levels_on_adjacent_sat_restrictions import ACCURACY


def cyclic_runs():
    cases = 0
    for length in range(1, 13):
        for g in range(2, 8):
            for prefix in (0, 1):
                for word in range(1 << length):
                    bits = [(word >> i) & 1 for i in range(length)]
                    extended = [prefix] + bits
                    descents = sum(a > b for a,b in zip(extended, extended[1:] + extended[:1]))
                    sampled = bits[::g]
                    transitions = sum(a != b for a,b in zip(sampled, sampled[1:]))
                    assert transitions <= 2 * descents
                    if all(sampled):
                        assert bits.count(0) <= (g-1) * descents
                    if length // 2 < g or len(set(sampled)) == 1:
                        assert min(bits.count(0),bits.count(1)) <= (g-1) * descents
                    cases += 1
    return cases


def hole_word(d, cap, g):
    """Put one failing clause per unmarked position in the first cap full gaps."""
    p = d.parent
    raw = p.lift(0)
    guard = p.variables + 1
    for run in range(cap):
        start, end = run*g + 1, (run+1)*g
        assert end <= len(p.original)
        for j in range(start, end):
            raw ^= 1 << (p.copies[guard][p.variables+j] - 1)
            private = 2*p.variables + 2 + 7*j
            for name in (j+1, guard+j+1, private, private+3):
                for copy in p.copies[name]:
                    raw ^= 1 << (copy-1)
        raw |= 1 << (d.wires[guard][p.variables+end-1]-1)
    return d.repairs.representative(raw)


def sharp_holes():
    cases = []
    for m in (16,32,64):
        rows = tuple((-(i+1),m+i+1,m+i+2) for i in range(m))
        d = GuardDecoder(guarded_three_contact_source(rows,2*m+1))
        for cap in range(1,(3*m-1)//32 + 1):
            t = PassageChecks(d,cap)
            selected = hole_word(d, cap, t.spacing)
            raw = d.repairs.graph.old_word(selected)
            v = d.decode(selected)
            loss = literal_score(rows,v.word,d.parent.variables)
            assert v.inactive == loss == len(v.failed) == (t.spacing-1)*cap
            assert v.wire_discrepancies == v.discrepancies == v.helper_ones == cap
            assert 0 < loss <= t.loss_budget and t.accepts(raw)
            if t.rows <= 4096:
                assert t.query().digit(raw) == 0
            cases.append((m,cap,t.spacing,loss,t.rows))
    return cases


def high_degree_and_random():
    rows,n = flat_no_formula(4)
    d = GuardDecoder(guarded_three_contact_source(rows,n))
    ref = d.active_profile(1, ((1,0,0),)*4 + ((0,0,0),)*28)
    raw = d.repairs.graph.old_word(ref)
    v = d.decode(ref)
    t = PassageChecks(d,1)
    assert v.inactive == 0 and v.discrepancies == 1 and len(v.failed) == 4
    assert literal_score(rows,v.word,n) == 4 and t.query().digit(raw) != 0
    rows,n = unique_chain(4)
    d = GuardDecoder(guarded_three_contact_source(rows,n))
    g = d.repairs.graph
    starts = (d.encode(0), d.repairs.representative(d.parent.lift()))
    factors = component_options(g,starts[0],6)
    rng = Random(106810)
    legal = accepted = accepted_damaged = 0
    for cap in (0,1,2,3):
        t = PassageChecks(d,cap)
        query = t.query()
        for trial in range(100):
            match = starts[trial % 2]
            for group,opts in rng.choices(factors,k=rng.randrange(6)):
                match = (match & ~group) | rng.choice(opts)
            checked = d.decode(match)
            raw = g.old_word(match)
            if checked.discrepancies > cap:
                continue
            legal += 1
            assert t.accepts(raw) == (query.digit(raw) == 0)
            if t.accepts(raw):
                actual = literal_score(rows,checked.word,n)
                assert actual == len(checked.failed) <= t.loss_budget
                accepted += 1
                accepted_damaged += bool(checked.discrepancies)
    assert accepted_damaged > 0
    return legal, accepted, accepted_damaged


def affine_families():
    rng = Random(51480)
    checked = clauses = entries = lifts = 0
    prices = []
    for cells,pieces in ((1,1),(5,3),(8,8)):
        rows,n = unique_chain(cells)
        d = GuardDecoder(guarded_three_contact_source(rows,n))
        choices = [tuple(j for j,lit in enumerate(row) if lit<0) for row in rows]
        if cells == 1:
            menus = list(product(*choices))
            assert len(menus) == 24
        else:
            menus = [tuple(rng.choice(group) for group in choices) for _ in range(3)]
        for menu in menus:
            lifts += 1
            family = ChainPassageWords(cells,pieces,menu,decoder=d)
            legal = []
            split = d.repairs.split
            for u in range(1 << pieces):
                word = family.word(u)
                count = sum(family.bounds[j+1]-family.bounds[j] for j in range(pieces) if u >> j & 1)
                result = d.project(word)
                loss = 2*count
                assert result.discrepancies == result.wire_discrepancies == (u ^ (u << 1)).bit_count()
                assert literal_score(rows,result.word,n) == len(result.failed) == loss
                assert result.inactive == 8*count and result.helper_ones == 0
                if cells < 8 or u in (0,1,15,85,255):
                    match = matching_for_word(d.repairs.graph,word)
                    assert is_matching(d.repairs.graph,match) and d.repairs.graph.old_word(match) == word
                    assert literal_score(split.source.clauses,word,split.source.variables) == 0
                    clauses += len(split.source.clauses)
                legal.append(32*loss < 3*len(rows))
                checked += 1
            if cells == 8:
                code = [sum((((u>>3) ^ (j & u & 7).bit_count()) & 1) << j for j in range(8))
                        for u in range(16)]
                assert all(legal[a^b] == (a==b) for a in code for b in code)
                assert max(((a^b)^((a^b)<<1)).bit_count() for a in code for b in code) == 8
                entries += len(code)**2
                probes = [1 << (d.repairs.printed.ports[d.parent.copies[i+1][0]-1][0]-1)
                          for i in (0,1,2,4)]
                query = TritQuery(split.source.variables,tuple(probes)+(sum(probes),),(1,)*5)
                assert [u for u in code if query.digit(family.word(u)) == 0] == [0]
                prices.append((cells, len(code), len(query.rows)))
    return lifts, checked, clauses, entries, prices


def false_positive_counts():
    # Normalize the offset to accept the zero address. Complementing a row only reverses its sign.
    masks = {i: [(i&u).bit_count() % 2 for u in range(16)] for i in range(1,16)}
    smallest = []
    cases = 0
    for width in range(5):
        best = 16
        for rows in combinations(masks,width):
            for signs in product((1,2),repeat=width):
                accepted = sum(sum(sign*masks[row][u] for row,sign in zip(rows,signs)) % 3 == 0
                               for u in range(16))
                assert accepted * (1+width+comb(width,2)) >= 16
                best = min(best,accepted)
                cases += 1
        smallest.append(best)
    # Three independent bits already have a nonempty subset of coefficients summing to zero.
    assert smallest == [16,8,4,4,2], smallest
    return cases, smallest


def native_controls():
    family,body = marked_family(4)
    probes = {deco:binary_endpoint_probes(family,deco)[:4] for deco in (False,True)}
    fixtures = ((unique_chain(1),True),((corners(),3),False),
                (unique_chain(3),True),((corners()*3,3),False))
    records = []
    raw_rows = 0
    for case,((rows,n),yes) in enumerate(fixtures):
        d = GuardDecoder(guarded_three_contact_source(rows,n))
        optimum = min(literal_score(rows,x,n) for x in range(1 << n))
        assert (optimum == 0) == yes and (yes or 32*optimum >= 3*len(rows))
        f = d.repairs.graph.old_word(d.repairs.representative(d.parent.lift()))
        target = d.repairs.graph.old_word(d.encode(0))
        for cap in range(4):
            t = PassageChecks(d,cap)
            compact = CompactBudget(t.binding,cap)
            q = t.query().on_extension(compact.variables)
            for v in (f,target):
                word = compact.extension(v)
                legal = d.project(v).discrepancies <= cap
                digit = q.digit(word)
                assert (literal_score(compact.clauses,word,compact.variables)==0) == legal
                if v == f:
                    assert digit == 1
                if v == target and yes:
                    assert legal and digit == 0
                assert not (legal and not yes and digit==0)
                raw_rows += len(compact.clauses)
                if len(q.rows) <= 14:
                    raw_rows += complete_predicate(q, compact.clauses, word, legal)
            expected = int(not yes)
            tag = case | (cap << 2)
            choices = tuple((tag>>i)&1 for i in range(4)) + (0, expected)
            for deco in probes:
                native = family.native(choices,deco)
                assert read_endpoint_word(native.row,probes[deco]) == tag
                lo,hi = digit_intervals(native.rows,len(native.invert),sum(native.invert))[expected]
                assert (hi-lo)/2 <= ACCURACY
                assert sum((lo+hi)/2 >= cut for cut in fixed_category_cuts(
                    native,len(family.source(choices)),body)) == expected
                records.append(native.rows)
    return len(records), raw_rows, sorted(set(records))


if __name__ == "__main__":
    print("cyclic majority, run and marked-change bounds", cyclic_runs(), flush=True)
    print("clause count, cap, spacing, attained original loss, row width", sharp_holes(), flush=True)
    print("budget-legal, accepted and damaged accepted native draws", high_degree_and_random(), flush=True)
    print("selection lifts, affine words, checked literal rows, identity entries, five-row controls",
          affine_families(), flush=True)
    print("trit polynomials and minimum accepted code words", false_positive_counts(), flush=True)
    print("complete numerical records, true clauses and printer sizes", native_controls(), flush=True)
