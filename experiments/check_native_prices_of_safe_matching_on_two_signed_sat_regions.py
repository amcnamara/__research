"""Price the unmodified safe matching on two complete signed SAT service regions."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import comb
from random import Random

from binary_low_services_on_numbered_sat import BinaryLowSource, binary_low_numbered_word
from charged_quartet_cuts_on_expanding_sat_sources import closest_scope_choices
from check_articulation_service_words_on_binary_low_sat import fork_holes, scope_rules
from check_binary_low_services_on_signed_sat_covers import literal_loss, make_rows
from check_held_out_native_entry_of_the_two_plus_three_sat_service import ROW
from check_matched_last_words_on_two_scope_socket_prints import matched_native_packet
from check_optimized_pivots_after_three_nearest_sat_repairs import optimized_mean
from check_original_sat_bits_in_repeated_bank_signatures import repeated_tables
from check_sat_loss_at_five_row_junctions import print_native
from check_separating_mixed_services_on_numbered_sat import joined_grids, positive_native_rows
from independent_separating_parities_for_two_scope_sat import read_scopes
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from recovering_original_clauses_from_repeated_query_evaluations import recover_original
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from reframing_safe_matching_on_two_signed_sat_regions import internal_representatives, matching_frame, signed_rows
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


def binomial_price():
    """Construct exact integer tails, then certify the degree-fourteen Bernstein coefficients."""
    size = 15
    price = [0] * (2*size+1)
    for threshold in range(1, size+1):
        coeff = [0] * (size+1)
        for i in range(threshold, size+1):
            for a, b in product(range(i+1), range(size-i+1)):
                coeff[a+b] += comb(size, i)*comb(i, a)*comb(size-i, b)*(-1)**b * 3**(size-i-b)
        for a, b in product(range(size+1), repeat=2):
            price[a+b] += coeff[a]*coeff[b]*(-1)**b
    assert all(price[j] == 0 for j in range(1, len(price), 2))
    h = [F(n, 4**(2*size)) for n in price[::2]]
    degree = size-1
    bernstein = [sum(-h[j+1]*F(comb(i, j), comb(degree, j)) for j in range(i+1))
                 for i in range(degree+1)]
    assert all(a > b for a, b in zip(bernstein, bernstein[1:]))
    mu, sharp = h[0], bernstein[0]
    assert mu == bernstein[-1] == F(405989817103029675, 2**57)
    assert sharp == F(672210690907149225, 2**57)
    checks = 0
    for i in range(-40, 41):
        bias = F(i, 40)
        z = bias*bias
        exact = optimized_mean((1+bias)/4, (1-bias)/4)
        assert exact == sum(c*z**j for j, c in enumerate(h))
        assert mu-exact == z*sum(c*comb(degree, j)*z**j*(1-z)**(degree-j)
                                 for j, c in enumerate(bernstein))
        assert mu-sharp*z <= exact <= mu-mu*z
        checks += 1
    return mu, sharp, checks


def first_repetition(decay, threshold):
    low, high = 0, 1
    while decay**high >= threshold:
        high *= 2
    while high-low > 1:
        middle = (low+high)//2
        if decay**middle < threshold:
            high = middle
        else:
            low = middle
    assert decay**high < threshold <= decay**(high-1)
    return high


def repetition_checks(mu, sharp):
    epsilon = F(1, 2**40)
    variation = 3*epsilon + 5*epsilon/(1-epsilon)
    gap = mu-F(45, 16)/(1-epsilon)-F(15, 2**26)-915*variation
    results = []
    for p in (F(1, 30), F(7, 135), F(23, 375), F(62, 960), F(1, 15)):
        decay = 1-p/5
        pair = first_repetition(decay, gap/sharp), first_repetition(decay, (2*gap/15)**2)
        results.append(pair)
    assert results == [(1035, 2211), (664, 1419), (561, 1198), (533, 1138), (516, 1102)]
    return results


def boundary_source(side):
    """Orient each fork cycle in two paths from one boundary vertex to the opposite one."""
    width = side**2
    cut = {0, width//2}
    edges, incoming = [], {}
    for shore, layer in product(range(2), repeat=2):
        for j in range(width):
            a, b = (shore, layer, j), (shore, layer, (j+1) % width)
            edges.append((a, b))
            incoming[a, b] = b if j < width//2 else a
    for shore in range(2):
        for j in sorted(set(range(width))-cut):
            a, b = (shore, 0, j), (shore, 1, j)
            edges.append((a, b))
            incoming[a, b] = b
    for layer, j in product(range(2), sorted(cut)):
        a, b = (0, layer, j), (1, layer, j)
        edges.append((a, b))
        incoming[a, b] = a if j == 0 else b
    signs = {}
    for a, b in edges:
        signs.setdefault(a, []).append(incoming[a, b] == a)
        signs.setdefault(b, []).append(incoming[a, b] == b)
    holes = {h: fork_holes(bits.index(sum(bits) == 1)) if h[0] == 0 else (0, 1, 7)
             for h, bits in signs.items()}
    return make_rows(scope_rules(edges, holes))


def frame_checks():
    sizes = []
    boundary = []
    for side in (2, 3, 4, 5, 6, 8, 10, 12, 15, 20):
        for rows, forced in ((joined_grids(side), False), (boundary_source(side), True)):
            model = BinaryLowSource(Counter(rows))
            previous = model.fit()
            result = matching_frame(model.counts)
            m = side**2
            assert result.matching_size == 5*m+2
            assert literal_loss(rows, result.reference) == 0
            assert literal_loss(rows, result.word) <= 3*result.changed_highs
            assert sum(any(result.word[v] != result.reference[v] for v in h)
                       for h in model.forks) == result.changed_highs
            renamed = signed_rows(model.counts, result.signed_names)
            checked = BinaryLowSource(renamed).fit()
            assert not any(checked.word.values()) and checked.failed == literal_loss(rows, result.word)
            if forced:
                assert result.unmatched_roots == 2 and result.changed_highs >= 2
                assert checked.failed == 0
                boundary.append((side, result.unmatched_roots, result.changed_highs, checked.failed))
            else:
                assert previous.failed == m-2 and previous.word == model.match({})
                assert result.unmatched_roots == result.changed_highs == checked.failed == 0
                sizes.append((side, previous.failed, checked.failed))
    return sizes, boundary


def orientation_checks():
    graphs = nominations = 0
    for n in (3, 4, 5):
        edges = list(combinations(range(n), 2))
        for state in product((-1, 0, 1), repeat=len(edges)):
            active = {i: edge if sign == 1 else edge[::-1]
                      for i, (edge, sign) in enumerate(zip(edges, state, strict=True)) if sign}
            degrees = Counter(v for pair in active.values() for v in pair)
            if any(degrees[v] < 2 for v in range(n)):
                continue
            marked = internal_representatives(active)
            out = {h for h, e in marked.items() if active[e][0] == h}
            assert len(set(marked.values())) == n and all(h in active[e] for h, e in marked.items())
            assert all(a in out or b not in out for a, b in active.values())
            graphs += 1
            nominations += n
    return graphs, nominations


def numbered_product_labels(rows, rules, frame):
    """Run the published signed inverse on the complete two-copy tables in each bank frame."""
    n, relations, unions, meanings, tables = repeated_tables(rules, dictator_gauge=0)
    names = sorted({abs(v) for row in rows for v in row})
    valid_corners = {scope: set(range(8))-set(excluded) for scope, excluded in rules}
    product_labels = []
    for aliases in ({v: v for v in names}, frame.signed_names):
        def order(q):
            if q not in meanings:
                return (2, q)
            variable, phase = meanings[q]
            copy, site = divmod(variable, n)
            assert phase == 0
            return (copy, abs(aliases[site]), q)

        banks = {q for indices, _ in relations for q in indices}
        numbered = {q: j for j, q in enumerate(sorted(banks, key=order), 1)}
        recovered_relations, recovered_union, physical = [], [], []
        for (indices, feasible), domain, (_, values) in zip(relations, unions, tables, strict=True):
            changed = [i for i, q in enumerate(indices) if q in meanings and aliases[meanings[q][0] % n] < 0]
            def flip(label):
                if not changed:
                    return label
                bits = list(label)
                for i in changed:
                    bits[i] ^= 1
                return tuple(bits)
            moved = {flip(label): values[label] for label in domain}
            recovered_relations.append(([numbered[q] for q in indices],
                                        {flip(label): witnesses for label, witnesses in feasible.items()}))
            recovered_union.append(moved.keys())
            physical.append(moved)
        original = recover_original(recovered_relations, recovered_union)
        for q, (variable, _) in meanings.items():
            copy, site = divmod(variable, n)
            assert abs(original.bank_literals[numbered[q]]) == copy*len(names)+abs(aliases[site])
        named_rows = Counter(signed_rows(Counter(rows), aliases))
        normalized = {tuple(sorted(((1 if lit > 0 else -1)*(abs(lit)+copy*len(names))
                                    for lit in row), key=abs)) for row in named_rows for copy in (0, 1)}
        assert set(original.clauses) == normalized
        source = BinaryLowSource(Counter(original.clauses))
        earlier = source.fit().word
        single = BinaryLowSource(named_rows).fit().word
        assert all(earlier[copy*len(names)+v] == bit for v, bit in single.items() for copy in (0, 1))
        chosen = closest_scope_choices(original, recovered_relations, earlier)
        answers = {tuple(scope for scope, _ in selected): values[label]
                   for label, (selected, _), values in zip(chosen, tables, physical, strict=True)}
        for scopes, values in answers.items():
            for high_or_low, value in zip(scopes, values, strict=True):
                bits = sum((single[abs(aliases[v])] ^ (aliases[v] < 0)) << j for j, v in enumerate(high_or_low))
                valid = valid_corners[high_or_low]
                assert value in valid and (value ^ bits).bit_count() == min((w ^ bits).bit_count() for w in valid)
        product_labels.append(answers)
    return product_labels, (len(relations), sum(map(len, unions)), len(banks))


def literal_control():
    rows = joined_grids(2)
    entries = Counter(rows)
    prior = BinaryLowSource(entries).fit().word
    frame = matching_frame(entries)
    totals, holes, _ = read_scopes(entries)
    lows = sorted((s for s in totals if totals[s] == 2),
                  key=lambda s: (sum(prior[v] << j for j, v in enumerate(s)) not in holes[s], s))
    rules = [(s, tuple(sorted(holes[s]))) for s in [*lows, *sorted(s for s in totals if totals[s] == 3)]]
    (bad, good), tables = numbered_product_labels(rows, rules, frame)
    paired = {s: (good[s], bad[s]) for s in good}
    packet = matched_native_packet(rules, (tables, frame.word, prior, paired))
    results = []
    for decorated in (False, True):
        blocks = print_native(packet.rows, decorated)[2]
        printed = [tuple(reversed(clause)) for block in blocks for clause in block]
        packet.shuffle_rng.shuffle(printed)
        record, mode = record_from_native(printed)
        assert record.rows == packet.rows and mode == decorated
        stars = {s.pivot: record.rows[30*j:30*j+30] for j, s in enumerate(record.stars)}
        ids = {abs(v): abs(v) for clause in printed for v in clause}
        scores = []
        for labels in (bad, good):
            bits = packet.read(labels)
            for flip in (0, 1):
                values = {v: t ^ flip for v, t in bits.items()}
                word, score = complete_literal_word(printed, record.rows, mode, ids, stars, values)
                assert word.keys() == ids.keys() and literal_loss(printed, word) == score
                scores.append(score)
        word, public = binary_low_numbered_word(printed)
        assert word.keys() == ids.keys() and literal_loss(printed, word) == public
        assert scores == [960, 960, 0, 0] and public == 0 and len(stars) == 128
        results.append((len(printed), scores, public))
    return tables, results


def heldout_control():
    raw, _, _ = positive_native_rows()
    results = []
    hashes = ("4df227a496c384761c8c75d4cc315ffa32ee4c14a20297b528ae1b0ffb0a61fa",
              "d659d975da111bd55f62d2d1943b527bca389c92b06d13be9e1715d86ab0a056")
    for decorated in (False, True):
        rng = Random(26133+int(decorated))
        printed = [tuple(rng.sample(row, 3)) for block in print_native(raw, decorated)[2] for row in block]
        rng.shuffle(printed)
        digest = sha256()
        for clause in printed:
            digest.update(ROW.pack(*clause))
        assert digest.hexdigest() == hashes[decorated]
        required = {abs(lit) for row in printed for lit in row}
        costs = []
        for callback in (None, lambda rows: matching_frame(rows).word):
            pair = numbered_triangle_services(printed, callback)
            assert pair.length == 4 and all(w.keys() == required for w in pair.words)
            literal = tuple(literal_loss(printed, w) for w in pair.words)
            assert literal == pair.costs
            costs.append((pair.old_loss, literal))
        assert costs == [(2, (8, 8)), (0, (0, 0))]
        results.append((len(printed), digest.hexdigest(), costs))
    return results


if __name__ == "__main__":
    mu, sharp, comparisons = binomial_price()
    print("Binomial price, sharp quadratic constant, direct prices and exact adjacent endpoints",
          mu, sharp, comparisons, repetition_checks(mu, sharp), flush=True)
    print("Original and reindexed matching losses; boundary roots, rerouted forks and literal loss",
          frame_checks(), flush=True)
    print("All small oriented graphs of minimum degree two and distinct nominated edges",
          orientation_checks(), flush=True)
    print("Complete two-copy tables, marked words and banks; independently scored native words",
          literal_control(), flush=True)
    print("Identical held-out prints, canonical and changed-frame triangle callbacks",
          heldout_control(), flush=True)
