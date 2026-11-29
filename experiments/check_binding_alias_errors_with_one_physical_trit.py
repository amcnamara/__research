"""Check error syndromes, literal affine guard words, and both complete numerical printers."""

from math import comb, isqrt
from random import Random

from alternating_cycle_distance_for_dense_gibbs_checks import is_matching, matching_for_word
from binding_alias_errors_with_one_physical_trit import (
    CompactBudget, GuardBinding, TritQuery, code_dimensions, detection_columns, guard_interval_basis, joint_zero_query)
from check_certified_dual_distance_on_a_signed_matching_source import extend_xors, literal_score
from check_physical_gibbs_comparisons_on_signed_matching_sources import marked_family
from check_rounding_partly_active_guarded_matchings import corners
from equality_of_recoded_physical_measurement_replies import recoded_predicates
from physical_gibbs_categories_in_the_endpoint_names import (
    binary_endpoint_probes, fixed_category_cuts, read_endpoint_word)
from physical_gibbs_comparisons_on_signed_matching_sources import digit_intervals, guarded_three_contact_source
from rounding_partly_active_guarded_matchings import GuardDecoder
from three_gibbs_levels_on_adjacent_sat_restrictions import ACCURACY


def xor_words(origin, vectors):
    words = [origin]
    for v in vectors:
        words += [w ^ v for w in words]
    return words


def code_controls():
    samples = digits = 0
    routes = set()
    for n in range(1, 13):
        for cap in range(n + 1):
            bch, greedy, identity = code_dimensions(n, cap)
            r, columns = detection_columns(n, cap)
            routes.add("full" if identity <= min(bch, greedy) else "BCH" if bch <= greedy else "greedy")
            assert len(columns) == n and all(0 <= c < 1 << r for c in columns)
            vals = xor_words(0, columns)
            bits = [sum(((c >> i) & 1) << j for j, c in enumerate(columns)) for i in range(r)]
            query = joint_zero_query(n + 1, bits + [(1 << n) | (1 << (n+1))])
            for word, syndrome in enumerate(vals):
                if word.bit_count() <= cap:
                    assert (syndrome == 0) == (word == 0)
                    samples += 1
                    for active in (0, 1):
                        assert (query.digit(word | (active << n)) == 0) == (active == 1 and word == 0)
                        digits += 1
    assert routes == {"BCH", "greedy", "full"}
    return samples, digits, sorted(routes)


def fixture(n):
    rows = tuple((-i, -i-1, -i-2) for i in range(1, n-1))
    return GuardDecoder(guarded_three_contact_source(rows, n))


def affine_controls():
    comparisons = literal = matchings = 0
    matrices = []
    decoder = fixture(9)
    binding = GuardBinding(decoder)
    graph, split = decoder.repairs.graph, decoder.repairs.split
    base, basis = guard_interval_basis(decoder)
    words = xor_words(base, basis)
    wire_mask = sum(1 << j for j in binding.wire)
    cost = []
    for e, word in enumerate(words):
        v = decoder.project(word)
        matched = matching_for_word(graph, word)
        assert is_matching(graph, matched) and graph.old_word(matched) == word
        assert literal_score(split.source.clauses, word, split.source.variables) == 0
        n = e.bit_count()
        assert v.wire_discrepancies == v.discrepancies == n + n % 2
        assert split.defects(word).bit_count() == n + n % 2 and split.defects(word) & ~wire_mask == 0
        assert v.dense == (1, 0) and not v.failed and not v.inactive and not v.helper_ones
        cost.append(v.wire_discrepancies)
        literal += len(split.source.clauses)
        matchings += 1
    for cap in range(7):
        if cap <= 4:
            q = binding.raw_query(cap)
            assert all((q.digit(words[e]) == 0) == (e == 0)
                       for e in range(len(words)) if cost[e] <= cap)
        index = [a for a in range(len(words)) if a.bit_count() <= cap // 2]
        for a in index:
            for b in index:
                assert cost[a ^ b] <= cap and (cost[a ^ b] == 0) == (a == b)
        size = len(index)
        lower = (isqrt(8*size-7) - 1) // 2
        while 1 + lower + comb(lower, 2) < size:
            lower += 1
        matrices.append((cap, size, lower))
        comparisons += size**2
    rng = Random(762083)
    fourier = 0
    for width in range(1, 10):
        for _ in range(12):
            q = TritQuery(split.source.variables,
                          tuple(rng.getrandbits(split.source.variables + 1) for _ in range(width)),
                          tuple(rng.choice((1,2)) for _ in range(width)))
            spectrum = [int(q.digit(w) == 0) for w in words]
            step = 1
            while step < len(spectrum):
                for start in range(0, len(spectrum), 2*step):
                    for i in range(start, start + step):
                        x, y = spectrum[i], spectrum[i+step]
                        spectrum[i], spectrum[i+step] = (x+y) % 3, (x-y) % 3
                step *= 2
            assert sum(bool(v) for v in spectrum) <= 1 + width + comb(width,2)
            fourier += len(spectrum)
    return matchings, literal, comparisons, matrices, fourier


def affine_square():
    d = fixture(3)
    b = GuardBinding(d)
    r = d.repairs
    v0, v1 = r.graph.old_word(r.representative(d.parent.lift())), r.graph.old_word(d.encode(0))
    a, c = d.parent.copies[1][:2]
    z = d.wires[1][0]
    packet, ports = next((packet, ports) for packet, ports in zip(r.old.packets, r.logical, strict=True)
                         if {i+1 for i, _ in packet} == {a, c, z})
    delta = sum(1 << port for (site,_), port in zip(packet, ports, strict=True) if site+1 in (c,z))
    words = (v0, v1, v0 ^ delta, v1 ^ delta)
    assert all(matching_for_word(r.graph, w) is not None for w in words)
    assert [d.project(w).wire_discrepancies for w in words] == [0, 0, 1, 1]
    for cap in (1, 2, len(b.order)):
        budgets = (CompactBudget(b, cap),) if cap == len(b.order) else (b.prefix_budget(cap), CompactBudget(b, cap))
        for budget in budgets:
            q = budget.query if isinstance(budget, CompactBudget) else b.prefix_query(budget)
            w, x, y, z = (budget.extension(v) for v in words)
            assert w ^ x ^ y ^ z == 0
            assert [q.digit(v) == 0 for v in (w,x,y,z)] == [False, True, False, False]
            assert all(literal_score(budget.clauses, v, budget.variables) == 0 for v in (w,x,y,z))
    return len(words)


def mask_controls():
    rng = Random(4943105)
    counts = []
    d = fixture(3)
    b = GuardBinding(d)
    s = d.repairs.split
    base = d.repairs.graph.old_word(d.encode(0))
    for cap in (0, 1, 2, 5, 16, len(b.order)//2, len(b.order)):
        prefix = b.prefix_budget(cap)
        compact = CompactBudget(b, cap)
        reprint = s.source.clauses
        extra = compact.clauses[len(reprint):]
        assert all(len(row) == len({abs(v) for v in row}) == 3 for row in extra)
        assert len(extra) <= 75 * len(b.order) + 100
        for n in sorted({0, 1, max(0, cap-1), cap, min(len(b.order), cap+1), len(b.order)}):
            indices = rng.sample(list(b.order), n)
            word = base ^ sum(1 << (s.original.variables+i) for i in indices)
            for c in (prefix, compact):
                ext = c.extension(word)
                assert literal_score(c.clauses[len(reprint):], ext, c.variables) == int(n > cap)
                if n <= cap:
                    q = compact.query if c is compact else b.prefix_query(prefix)
                    assert (q.digit(ext) == 0) == set(indices).isdisjoint(b.wire)
        counts.append((cap, len(prefix.clauses)-len(reprint), len(extra)))
    return counts


def complete_predicate(query, clauses, word, legal):
    predicates = recoded_predicates(clauses, query.variables, query.rows, query.signs, 0)
    n = query.variables
    values = [((word | (1 << n)) & r).bit_count() % 2 for r in query.rows]
    filled = word | sum(v << (n+j) for j,v in enumerate(values))
    masks = [(r % (1 << n)) | (1 << (n+j)) for j,r in enumerate(query.rows)]
    end, packed = extend_xors(n + len(masks), filled, masks)
    state = 0
    packed |= 1 << (end+3)
    for j,(v,sign) in enumerate(zip(values, query.signs, strict=True), 1):
        state = (state + v*sign) % 3
        packed |= 1 << (end + 3 + 3*j + state)
    assert [literal_score(rows, packed, end + 3 + 3*(len(values)+1)) == 0 for rows in predicates] == [
        legal and state < 2, legal and state == 0]
    return sum(map(len, predicates))


def native_controls():
    all_rows = 0
    family, body = marked_family(7)
    probes = {deco: binary_endpoint_probes(family,deco)[:7] for deco in (False, True)}
    records = []
    c8 = corners()
    inputs = ((((-1,-2,-3),), 0), (c8, 1), (c8*2, 2), (c8*3, 3), ((c8[:-1]+c8[:1])*3, 0))
    for case, (rows, expected_optimum) in enumerate(inputs):
        d = GuardDecoder(guarded_three_contact_source(rows, 3))
        b = GuardBinding(d)
        g = d.repairs.graph
        best = min(range(8), key=lambda v: literal_score(rows,v,3))
        optimum = literal_score(rows,best,3)
        assert optimum == expected_optimum
        fb = g.old_word(d.repairs.representative(d.parent.lift()))
        active = g.old_word(d.encode(best))
        island = g.old_word(d.guard_island(0,0))
        assert d.project(island).dense == (1,0) and d.project(island).discrepancies == 2
        for cap in range(4):
            prefix, compact = b.prefix_budget(cap), CompactBudget(b, cap)
            raw = b.raw_query(cap).on_extension(prefix.variables)
            for mode,(c,q) in enumerate(((prefix, raw), (prefix, b.prefix_query(prefix)), (compact, compact.query))):
                attained = []
                for v in (fb, active, island):
                    word = c.extension(v)
                    charge = d.project(v)
                    legal = charge.discrepancies <= cap
                    assert (literal_score(c.clauses,word,c.variables) == 0) == legal
                    all_rows += len(c.clauses)
                    if legal:
                        digit = q.digit(word)
                        assert (digit == 0) == (not charge.wire_discrepancies and bool(v >> b.guard & 1))
                        attained.append(digit)
                    # Exercise both nested ternary tables literally on the smallest family at signed width.
                    if case == 0 and (mode != 0 or cap in (1, 2)):
                        all_rows += complete_predicate(q, c.clauses, word, legal)
                digit = min(attained)
                assert digit == int(optimum > cap)
                tag = case | (cap << 3) | (mode << 5)
                bits = tuple((tag >> i) & 1 for i in range(7))
                choices = bits + (int(digit == 2), int(digit > 0))
                for deco in probes:
                    native = family.native(choices, deco)
                    read = read_endpoint_word(native.row, probes[deco])
                    assert (read & 7, read >> 3 & 3, read >> 5) == (case,cap,mode)
                    lo, hi = digit_intervals(native.rows, len(native.invert), sum(native.invert))[digit]
                    estimate = (lo + hi) / 2
                    assert (hi-lo)/2 <= ACCURACY
                    assert sum(estimate >= cut for cut in fixed_category_cuts(
                        native, len(family.source(choices)), body)) == digit
                    records.append((read, native.rows))
    return len(records), all_rows, sorted({s for _,s in records})


if __name__ == "__main__":
    print("support patterns, trit digits and code constructions", code_controls(), flush=True)
    print("affine native words, literal rows, equality entries and rank bounds", affine_controls(), flush=True)
    print("one-row obstruction on the extended register square", affine_square(), flush=True)
    print("cap, original threshold clauses, compact counter clauses", mask_controls(), flush=True)
    print("complete endpoint records, literal rows, physical clause counts", native_controls(), flush=True)
