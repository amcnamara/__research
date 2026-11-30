"""Read three nearest feasible labels at a recovered two-plus-three SAT scope."""

from collections import Counter
from dataclasses import dataclass

from charged_quartet_cuts_on_expanding_sat_sources import closest_numbered_word, primary_evaluations
from independent_separating_parities_for_two_scope_sat import matching_word
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from ordered_connected_words_from_weighted_signed_cuts import block_lengths
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word
from tolerant_qhorn_charts_for_the_recovered_sat_clauses import grouped


def minimum_charge_center(clauses):
    word, _cycle_loss, _matching_charge = matching_word(Counter(clauses))
    return word


def repaired_corners(corner, forbidden):
    if corner not in forbidden:
        return (corner,) * 3
    result = []
    for start in range(3):
        for off in range(3):
            trial = corner ^ (1 << ((start + off) % 3))
            if trial not in forbidden:
                result.append(trial)
                break
        else:
            raise ValueError("the forbidden corner has no legal distance-one repair")
    return tuple(result)


def three_nearest_labels(original, relations, center):
    """Use the three cyclic orders of the received site IDs at each violated triple."""
    holes = grouped(original.clauses)
    choices = []
    for axes, (_, witnesses) in zip(original.local_axes, relations, strict=True):
        sites = {abs(lit) for _, lit in axes}
        triples = [scope for scope in holes if sites.issuperset(scope)]
        if len(sites) != len(axes) or 3 * len(triples) != len(sites):
            raise ValueError("the received product sites do not form disjoint old triples")
        if {v for scope in triples for v in scope} != sites:
            raise ValueError("the recovered old scopes overlap in this question")
        targets = [{} for _ in range(3)]
        for scope in triples:
            corner = sum(center[v] << k for k, v in enumerate(scope))
            for word, repaired in zip(targets, repaired_corners(corner, holes[scope]), strict=True):
                word.update((v, (repaired >> k) & 1) for k, v in enumerate(scope))
        by_bits = {tuple(label[k] ^ (lit < 0) for k, lit in axes): label for label in witnesses}
        if len(by_bits) != len(witnesses):
            raise ValueError("an old product evaluation has two different received labels")
        choices.append(tuple(by_bits[tuple(word[abs(lit)] for _, lit in axes)] for word in targets))
    return choices


def evaluated_exterior(indices, relations, choices, reader):
    """Read a signed dictator (0, 1, 2) or the majority of all three evaluations (3)."""
    if reader not in range(4):
        raise ValueError("expected a single repair or their majority")
    bits = {}
    for labels, (_, words) in zip(choices, relations, strict=True):
        atoms = [words[label] for label in labels]
        if atoms[0].keys() != atoms[1].keys() or atoms[0].keys() != atoms[2].keys():
            raise ValueError("the three evaluations have different mask names")
        for v in atoms[0]:
            bit = atoms[reader][v] if reader < 3 else int(sum(atom[v] for atom in atoms) >= 2)
            if bits.setdefault(v, bit) != bit:
                raise ValueError("a shared folded name received conflicting bits")
    return {v: bits[abs(w)] ^ (w < 0) for v, w in indices.signed_name.items()}


def nearest_numbered_word(printed, reader=3, *, center=minimum_charge_center):
    """Try the signed inverse, restore both orientations and score on the input clauses."""
    if reader not in range(4):
        raise ValueError("expected reader 0, 1, 2 or 3")

    def evaluate(rows, old_word):
        indices, relations, original = primary_evaluations(rows)
        choices = three_nearest_labels(original, relations, old_word(original.clauses))
        return evaluated_exterior(indices, relations, choices, reader)

    return closest_numbered_word(printed, center, read_primary=evaluate)


def ordered_slot_exteriors(record):
    """Transport the declared pivotal pattern from the first numbered star at each valid divisor."""
    variables = {abs(lit) for row in record.rows for lit in row[1:]}
    for length, quotient in full_block_quotients(record, block_lengths(len(record.stars))):
        template = {}
        cursors = [0, 0]
        for p, a, b in record.rows[:30]:
            bank = int(p < 0)
            slot = cursors[bank]
            cursors[bank] += 1
            forced = slot % 3
            values = [(slot // 3) % 2] * 3
            values[forced] = 0
            if bank:
                values[(forced+1) % 3] = 0
                values[(forced+2) % 3] = 1
            for side, literal in enumerate((a, b)):
                name, gauge = quotient.coordinates[abs(literal)]
                template[name] = tuple(bit ^ int(side == 1 and j == forced) ^ (literal < 0) ^ gauge
                                       for j, bit in enumerate(values))
        if len(template) != 60 or set(template) != {quotient.coordinates[v][0] for v in variables}:
            continue
        singles = [{v: template[quotient.coordinates[v][0]][j] ^ quotient.coordinates[v][1]
                    for v in variables} for j in range(3)]
        majority = {v: int(sum(word[v] for word in singles) >= 2) for v in variables}
        yield length, (*singles, majority)


@dataclass
class ScoredSlotWords:
    length: int
    tested_lengths: tuple
    # For each of the three singles then majority, both (full named word, literal cost) pairs.
    readouts: tuple


def numbered_slot_words(printed):
    """Select one scored comparison from the signed clauses using the public ordered-slot pattern."""
    printed = tuple(tuple(row) for row in printed)
    source, decorated = record_from_native(printed)
    stars = {s.pivot: source.rows[30*j:30*j+30] for j, s in enumerate(source.stars)}
    names = {abs(v): abs(v) for row in printed for v in row}

    def complete(exterior):
        return tuple(complete_literal_word(printed, source.rows, decorated, names, stars,
                                           {v: b ^ flip for v, b in exterior.items()}) for flip in (0, 1))

    best = None
    tested = []
    for length, exteriors in ordered_slot_exteriors(source):
        tested.append(length)
        majority = complete(exteriors[3])
        costs = [cost for _, cost in majority]
        score = (max(costs), sum(costs))
        if best is None or score < best[0]:
            best = score, length, exteriors, majority
        if score == (0, 0):
            break
    if best is None:
        raise ValueError("no certified quotient has the sixty-slot frame")
    _, length, exteriors, majority = best
    singles = tuple(complete(exterior) for exterior in exteriors[:3])
    return ScoredSlotWords(length, tuple(tested), (*singles, majority))
