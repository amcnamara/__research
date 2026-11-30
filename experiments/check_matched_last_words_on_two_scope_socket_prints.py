"""Independent old-clause, binary-cover, and literal native score controls."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations, product
from math import comb
from random import Random

from sympy import Matrix, eye

from check_original_sat_bits_in_repeated_bank_signatures import repeated_tables
from check_parity_choices_and_matching_slices_on_two_scope_sat import received_counts
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from charged_quartet_cuts_on_expanding_sat_sources import closest_scope_choices
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from independent_separating_parities_for_two_scope_sat import matching_word, two_scope_word
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from recovering_original_clauses_from_repeated_query_evaluations import recover_original
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word
from setting_matched_sites_last_on_numbered_folded_sat import (
    last_matching_assignment, matching_last_numbered_word, matching_last_old_word,
)


BASE = ((0, 1, 2), (1, 4, 5), (2, 4, 5), (0, 1, 3), (2, 3, 4), (0, 3, 5))
IGNORED = (1, 4, 4, 0, 3, 0)
FIRST = (1, 4, 2, 0, 3, 5)


def clauses_on_cover(neighbors, switch=()):
    size = len(neighbors)
    incoming = defaultdict(list)
    rules = []
    for i, row in enumerate(neighbors):
        sites = tuple(3*i+p for p in range(3))
        free = next(p for p, v in enumerate(row) if v % 6 == IGNORED[i % 6])
        rules.append((sites, (0, 1 << free)))
        for p, v in enumerate(row):
            incoming[v].append((i, sites[p]))
    for j in range(size):
        edges = sorted(incoming[j])
        assert len(edges) == 3
        corners = (3, 5, 6)
        if j % 6 in (0, 2):
            axis = next(k for k, (i, _) in enumerate(edges) if i % 6 == 0)
            corners = tuple(h for h in range(8) if h >> axis & 1 and h.bit_count() >= 2)
        rules.append((tuple(v for _, v in edges), corners))
    return [(scope, tuple(h ^ sum((v in switch) << k for k, v in enumerate(scope)) for h in holes))
            for scope, holes in rules]


def local_losses(rules, bits):
    return [i for i, (scope, holes) in enumerate(rules)
            if sum(bits[v+1] << k for k, v in enumerate(scope)) in holes]


def partial_matchings():
    rng = Random(919)
    histogram = Counter()
    for ignored in product(range(3), repeat=6):
        rules = clauses_on_cover(BASE)
        for i, port in enumerate(ignored):
            phase = rng.randrange(8)
            rules[i] = rules[i][0], (phase, phase ^ (1 << port))
        for i in range(6, 12):
            rules[i] = rules[i][0], tuple(rng.sample(range(8), 3))
        result = last_matching_assignment(received_counts(rules))
        missed = local_losses(rules, result.word)
        assert all(i < 6 for i in missed)
        assert len(missed) == result.failed_clauses <= len(result.unmatched_lows)
        histogram[len(result.unmatched_lows)] += 1
    assert set(histogram) >= {0, 1}
    return dict(sorted(histogram.items()))


def audit_base():
    options = [perm for perm in permutations(range(6)) if all(j in BASE[i] for i, j in enumerate(perm))]
    charges = {perm: sum(j != IGNORED[i] for i, j in enumerate(perm)) for perm in options}
    assert len(charges) == 18 and min(charges.values()) == 2
    assert [perm for perm, cost in charges.items() if cost == 2] == [FIRST]
    assert sum(all(j != IGNORED[i] for i, j in enumerate(perm)) for perm in options) == 2
    residual = [{j for j in row if j not in (first, ignored)}
                for row, first, ignored in zip(BASE, FIRST, IGNORED, strict=True)]
    assert set.union(*(residual[i] for i in (1, 2, 3, 5))) == {1, 3, 5}
    assert max(sum(j in residual[i] for i, j in enumerate(p)) for p in permutations(range(6))) == 5
    rules = clauses_on_cover(BASE)
    counts = received_counts(rules)
    new = last_matching_assignment(counts)
    old, price, charge = matching_word(counts)
    parity = two_scope_word(counts)
    assert len(new.matched_sites) == 6 and not local_losses(rules, new.word)
    assert (price, charge) == (2, 2) and len(local_losses(rules, old)) == 1
    assert len(parity.omitted) >= 1
    blocked = sum(1 << (3*i+row.index(j)) for i, (row, j) in enumerate(zip(BASE, FIRST, strict=True)))
    flags = []
    for scope, holes in rules:
        mask = sum(1 << v for v in scope)
        flags.append((mask, {sum((h >> k & 1) << v for k, v in enumerate(scope)) for h in holes}))
    perfect = pinned = optimal_pins = 0
    for word in range(1 << 18):
        loss = [i for i, (mask, bad) in enumerate(flags) if word & mask in bad]
        perfect += not loss
        if not word & blocked:
            pinned += 1
            weighted = sum(2 if i < 6 else 3 for i in loss)
            assert weighted >= 2
            if weighted == 2:
                assert len(loss) == 1 and loss[0] < 6
                optimal_pins += 1
    assert perfect and optimal_pins
    return len(options), perfect, pinned, optimal_pins, len(local_losses(rules, parity.word))


def certified_doubles():
    rng = Random(78401)
    neighbors = BASE
    results = []
    for _ in range(3):
        n = len(neighbors)
        # Positive leading minors of 8I-S^t S certify every new absolute eigenvalue.
        for attempt in range(512):
            signed = Matrix.zeros(n)
            for i, row in enumerate(neighbors):
                for j in row:
                    signed[i, j] = 1 - 2*rng.randrange(2)
            a = 8*eye(n)-signed.T*signed
            # Bareiss elimination gives all leading minors in one integer pass.
            previous = 1
            entries = [list(map(int, a.row(i))) for i in range(n)]
            for k in range(n):
                minor = entries[k][k]
                if minor <= 0:
                    break
                for i in range(k+1, n):
                    for j in range(k+1, n):
                        entries[i][j] = (minor*entries[i][j]-entries[i][k]*entries[k][j])//previous
                previous = minor
            else:
                break
        else:
            raise AssertionError("no certified connected lift in the tested signings")
        neighbors = tuple(tuple(j + n*(sheet ^ (signed[i,j] == -1)) for j in row)
                          for sheet in range(2) for i, row in enumerate(neighbors))
        switch = {s for s in range(3*len(neighbors)) if rng.randrange(2)}
        rules = clauses_on_cover(neighbors, switch)
        counts = received_counts(rules)
        new = last_matching_assignment(counts)
        old, loss, charge = matching_word(counts)
        copies = len(neighbors)//6
        actual = local_losses(rules, old)
        assert new.failed_clauses == 0 and not new.unmatched_lows
        assert (loss, charge) == (2*copies, 2*copies)
        assert len(actual) == copies and max(actual) < len(neighbors)
        results.append((len(neighbors), 3*len(neighbors), loss, len(actual), attempt+1))
    return results


def old_clause_walk():
    rules = clauses_on_cover(BASE)
    occurrences = [set(scope) for scope, holes in rules for _ in holes]
    counts = Matrix([[len(a & b) for a in occurrences] for b in occurrences])
    assert all(sum(counts.row(i)) == 15 for i in range(len(occurrences)))
    base = Matrix([[int(j in row) for j in range(6)] for row in BASE])
    assert (base.T*base).eigenvals() == {9: 1, 4: 1, 2: 2, 1: 1, 0: 1}
    # The 18 contrasts within identical unsigned clauses vanish. The other twelve
    # dimensions are constant on each scope. Their count is weighted by its multiplicity.
    starts = [sum(len(h) for _, h in rules[:i]) for i in range(len(rules)+1)]
    reduced = Matrix([[sum(counts[starts[i], k] for k in range(starts[j], starts[j+1]))
                       for j in range(12)] for i in range(12)])
    block = (6*eye(6)).row_join(3*base).col_join((2*base.T).row_join(9*eye(6)))
    assert reduced == block
    assert counts.charpoly().all_coeffs() == block.charpoly().all_coeffs()+[0]*18
    assert Fraction(67, 75) < (2*Fraction(973, 1000)-1)**2
    assert Fraction(973, 1000)**2000 < Fraction(1, 2**75)
    return counts.shape, reduced.shape


def inverse_old_words(rules):
    n, relations, union, meaning, tables = repeated_tables(rules)
    old = recover_original(relations, union)
    spelling = {}
    for q, lit in old.bank_literals.items():
        v, flip = meaning[q]
        assert spelling.setdefault(abs(lit), (v, flip ^ (lit < 0))) == (v, flip ^ (lit < 0))
    assert len(spelling) == 2*n
    chosen = matching_last_old_word(old.clauses)
    earlier, price, charge = matching_word(Counter(old.clauses))
    assert (price, charge) == (4, 4)
    labels = closest_scope_choices(old, relations, chosen)
    previous = closest_scope_choices(old, relations, earlier)
    assert old.original_word(labels) == chosen
    mapped = {v: chosen[s] ^ f for s, (v, f) in spelling.items()}
    old_mapped = {v: earlier[s] ^ f for s, (v, f) in spelling.items()}
    corrected = set()
    product_labels = {}
    for a, b, (scopes, values) in zip(labels, previous, tables, strict=True):
        product_labels[tuple(scope for scope, _ in scopes)] = (values[a], values[b])
        for i, ((scope, holes), y, z) in enumerate(zip(scopes, values[a], values[b], strict=True)):
            x = sum(old_mapped[i*n+v] << k for k, v in enumerate(scope))
            assert y == sum(mapped[i*n+v] << k for k, v in enumerate(scope))
            assert y not in holes and z not in holes
            assert (x ^ z).bit_count() == (x in holes)
            if x != z:
                corrected.add((i, scope))
    assert len(corrected) == 2
    return (len(old.clauses), len(relations), sum(map(len, union))), mapped, old_mapped, product_labels


@dataclass
class MatchedNativePacket:
    rows: tuple
    # Physical clone -> (two old scopes, folded right mask, physical sign).
    evaluations: dict
    common_site: int
    switches: set
    copies: int
    shuffle_rng: Random

    def read(self, labels):
        result = {}
        for clone, (scopes, mask, sign) in self.evaluations.items():
            a, b = labels[scopes]
            result[clone] = ((mask >> (a + 8*b)) & 1) ^ sign
        return result


def matched_native_packet(rules, inverse):
    _, _, earlier, labels = inverse
    rng = Random(28763)
    holes = dict(rules)
    second = rules[0][0]
    low = next(scope for scope, bad in rules[:6]
               if sum(earlier[v] << j for j, v in enumerate(scope)) in bad)
    old_low = labels[low, second][1][0]
    axis = next(j for j, v in enumerate(low) if (old_low >> j & 1) != earlier[v])
    common = low[axis]
    high = next(scope for scope, _ in rules[6:] if common in scope)
    assert (labels[high, second][1][0] >> high.index(common) & 1) == earlier[common]

    # A real dictator left table examines the same designated old site on both banks.
    # Choose finite supported rows where both right masks read zero at the earlier label.
    by_bank = {}
    for scope in (low, high):
        perfect, nearest = labels[scope, second]
        bank = 1 ^ (nearest[0] >> scope.index(common) & 1)
        by_bank[bank] = scope, perfect, nearest
    assert set(by_bank) == {0, 1}
    sites, gauges = {}, {}
    bits = ({}, {})
    frame = []
    indices = rng.sample(range(67), 60)
    for r in range(30):
        bank = r // 15
        scope, perfect, nearest = by_bank[bank]
        chosen = rng.choice(holes[scope]), rng.choice(holes[second])
        domain = sum(1 << (a+8*b) for a, b in product(range(8), repeat=2)
                     if a != chosen[0] and b != chosen[1])
        forced = sum(1 << y for y in range(64)
                     if domain >> y & 1 and (y >> scope.index(common) & 1) == bank)
        assert 0 < forced < domain and domain.bit_count() == 49
        point = nearest[0]+8*nearest[1]
        a = rng.getrandbits(64) & domain & ~(1 << point)
        for j, mask in enumerate((a, a ^ forced)):
            folded = min(mask, domain ^ mask)
            key = scope, second, folded, indices[2*r+j]
            site = sites.setdefault(key, len(sites)+1)
            flip = gauges.setdefault(site, rng.randrange(2))
            sign = flip ^ (mask != folded)
            frame.append(-site if sign else site)
            for values, where in zip(bits, (perfect, nearest), strict=True):
                p = where[0]+8*where[1]
                assert domain >> p & 1
                value = flip ^ (folded >> p & 1)
                assert values.setdefault(site, value) == value
                assert value ^ sign == (mask >> p & 1)
        assert (a >> point & 1) == ((a ^ forced) >> point & 1) == 0
    source = (tuple(frame), tuple(-x for x in frame))
    copies = 64
    lift = SocketLift(source, copies, 64, Random(33867), by_sign=True)
    rows = ordinary_rows(tuple(lift.materialize()))
    clone_bits = [{i: values[s] for s, cloud in lift.clouds.items() for i in cloud} for values in bits]
    # Apply an undisclosed physical sign switch before numbering. Score only the displayed clauses.
    switches = {i for i in clone_bits[0] if rng.randrange(2)}
    rows = [(p, -a if abs(a) in switches else a, -b if abs(b) in switches else b) for p, a, b in rows]
    evaluations = {i: ((scope, second), mask, gauges[site] ^ (i in switches))
                   for (scope, second, mask, _index), site in sites.items()
                   for i in lift.clouds[site]}
    packet = MatchedNativePacket(tuple(rows), evaluations, common, switches, copies, rng)
    for j, values in enumerate(clone_bits):
        assert packet.read({scope: pair[j] for scope, pair in labels.items()}) == {
            i: bit ^ (i in switches) for i, bit in values.items()
        }
    return packet


def matched_native_control(rules, inverse, *, inspect_print=None):
    sizes, _, _, labels = inverse
    packet = matched_native_packet(rules, inverse)
    rows, copies = packet.rows, packet.copies
    clone_bits = [packet.read({scope: pair[j] for scope, pair in labels.items()}) for j in (0, 1)]
    reports = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        printed = [tuple(reversed(c)) for block in blocks for c in block]
        packet.shuffle_rng.shuffle(printed)
        record, mode = record_from_native(printed)
        assert mode == decorated and record.rows == tuple(rows)
        _, quotient = next(full_block_quotients(record, [copies]))
        coordinates = {v: quotient.coordinates[v] for v in clone_bits[0]}
        assert len({q for q, _ in coordinates.values()}) == 60
        stars = {s.pivot: rows[30*i:30*i+30] for i, s in enumerate(record.stars)}
        names = {abs(x): abs(x) for c in printed for x in c}
        costs = []
        for values in clone_bits:
            recovered = {}
            for v, (q, flip) in coordinates.items():
                b = values[v] ^ flip
                assert recovered.setdefault(q, b) == b
            for orientation in (0, 1):
                exterior = {v: recovered[q] ^ flip ^ orientation for v, (q, flip) in coordinates.items()}
                full, cost = complete_literal_word(printed, rows, decorated, names, stars, exterior)
                assert cost == literal_score(printed, full)
                costs.append(cost)
        assert costs == [0, 0, 15*copies, 15*copies]
        assert 32*costs[2] > 3*len(rows)
        # This retained record also has a (separate) clause-only exterior opposition solution.
        full, cost = matching_last_numbered_word(printed)
        assert cost == literal_score(printed, full) == 0
        reports.append((len(printed), len(stars), tuple(costs), cost))
        if inspect_print is not None:
            inspect_print(printed)
    return sizes, len(packet.switches), reports


def measured_collisions(rules, inverse):
    labels = inverse[3]
    arms = defaultdict(list)
    for scope, holes in rules:
        for j, v in enumerate(scope):
            arms[v].extend([(scope, j)]*len(holes))
    assert all(len(entries) == 5 for entries in arms.values())
    total = Fraction()
    for u, v in product(arms, repeat=2):
        projected = Counter()
        for (scope, j), (second, k) in product(arms[u], arms[v]):
            a, b = labels[scope, second][1]
            projected[(a >> j & 1) + 2*(b >> k & 1)] += 1
        collision = sum(Fraction(n, 25)**2 for n in projected.values())
        squares = sum(sum(Fraction(n, 25)*(-1)**(f >> i & 1) for i, n in projected.items())**2
                      for f in range(0, 16, 2))
        assert squares == 8*collision
        total += collision
    mean = total/len(arms)**2
    assert mean <= Fraction(74, 75)**2
    return len(arms)**2, mean


def channel_bound():
    p = Fraction(1, 4)
    tails = [sum(comb(15, k)*p**k*(1-p)**(15-k) for k in range(i, 16)) for i in range(1, 16)]
    fair = sum(t*t for t in tails)
    e = Fraction(1, 2**40)
    h = 3*e+5*e/(1-e)
    lower = (1-e)*(fair-Fraction(15, 2)*(Fraction(1, 2**25)+Fraction(74, 75)**1000)-15*61*h)
    assert lower > Fraction(2817, 1000) > Fraction(45, 16)
    return float(fair), float(lower)


if __name__ == "__main__":
    print("Base matchings, perfect words, words respecting prior pins, pinned optima, parity loss", audit_base())
    print("All 729 forbidden-port patterns by matching deficiency", partial_matchings())
    print("Certified double covers (shore, sites, earlier weighted and ordinary loss, signing trials)", certified_doubles())
    print("Literal old-clause walk and its quotient on repeated scopes", old_clause_walk())
    rules = clauses_on_cover(BASE)
    inverse = inverse_old_words(rules)
    print("Two-copy inverse and two numbered layout comparisons", matched_native_control(rules, inverse))
    print("True two-round designation pairs and measured squared bias", measured_collisions(rules, inverse))
    print("Exact fair binomial minimum and native lower bound at 2000 rounds", channel_bound())
