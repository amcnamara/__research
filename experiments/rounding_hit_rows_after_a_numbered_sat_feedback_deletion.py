"""Round the free deleted bits against the actual two banks and score both native words."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import comb

from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from ordered_connected_words_from_weighted_signed_cuts import block_lengths
from replaying_cut_orientations_on_the_numbered_folded_quotient import lift_literal_word
from signed_group_feedback_sets_on_numbered_sat_banks import (
    balanced_coordinates, minimum_balancing_set, opposition_graph,
)


@lru_cache(None)
def expected_minimum(fixed0, free0, fixed1, free1):
    numerator = sum(comb(free0, i)*comb(free1, j)*min(fixed0+i, fixed1+j)
                    for i in range(free0+1) for j in range(free1+1))
    return Fraction(numerator, 1 << (free0+free1))


def orbit_banks(rows):
    """Keep the actual pivot orientation and the whole exterior-sign conjugation."""
    originals = {}
    for p, a, b in rows:
        banks = originals.setdefault(abs(p), ([], []))
        banks[p < 0].append((a, b))
    orbits = {}
    for p, banks in originals.items():
        transforms = []
        for sign in (1, -1):
            sides = tuple(tuple(sorted(tuple(sorted((sign*a, sign*b))) for a, b in side))
                          for side in banks)
            transforms.extend(((sides, sign < 0, 0), (sides[::-1], sign < 0, 1)))
        key, conjugated, swapped = min(transforms)
        orbits.setdefault(key, []).append((p, conjugated, swapped))
    return orbits


def hit_forms(banks, removed, gauge):
    seen = set()
    result = []
    for bank in banks:
        forms = []
        for a, b in bank:
            u, v = abs(a), abs(b)
            support = tuple(x for x in (u, v) if x in removed)
            # A surviving pair already has opposite literals. Its failure is zero.
            difference = 1 ^ (a < 0) ^ (b < 0)
            parity = difference ^ gauge.get(u, 0) ^ gauge.get(v, 0)
            if not support:
                if parity:
                    raise ArithmeticError("a pair in the balanced remainder failed")
                continue
            if u == v or not seen.isdisjoint(support):
                raise ValueError("deleted addresses repeat inside this represented pivot")
            seen.update(support)
            forms.append((support, parity))
        result.append(tuple(forms))
    return tuple(result)


def conditional_counts(form, assigned):
    fixed = free = 0
    for sites, parity in form:
        if all(v in assigned for v in sites):
            for v in sites:
                parity ^= assigned[v]
            fixed += parity
        else:
            free += 1
    return fixed, free


@dataclass
class RoundedBanks:
    removed: frozenset
    touch_histogram: Counter
    joint_mean: Fraction
    pair_bound: Fraction
    exterior: dict
    pivots: dict
    losses: tuple
    paired_pivots: int


def round_deletion(rows, graph, removed, *, price_both=True):
    """Minimize the conditional bound for two returned words, or for their joint cost."""
    removed = frozenset(removed)
    coordinates = balanced_coordinates(graph, graph.keys()-removed)
    if coordinates is None or not removed <= graph.keys():
        raise ValueError("expected a balancing set of named exterior sites")
    gauge, _ = coordinates
    orbits = orbit_banks(rows)
    terms = []
    histogram = Counter()
    joint_mean = pair_bound = Fraction(0)
    paired_pivots = 0
    for banks, pivots in orbits.items():
        forms = hit_forms(banks, removed, gauge)
        plus = sum(not conjugated for _, conjugated, _ in pivots)
        dominant = max(plus, len(pivots)-plus)
        paired_pivots += 2*(len(pivots)-dominant)
        a, b = map(len, forms)
        mu = expected_minimum(0, a, 0, b)
        histogram[tuple(sorted((a, b)))] += len(pivots)
        joint_mean += len(pivots)*mu
        pair_bound += dominant*mu
        terms.append((forms, dominant if price_both else len(pivots), pivots))

    def objective(assigned):
        total = Fraction(0)
        for (left, right), weight, _ in terms:
            total += weight*expected_minimum(*conditional_counts(left, assigned),
                                             *conditional_counts(right, assigned))
        return total

    assigned = {}
    for v in sorted(removed):
        assigned[v] = 0
        zero = objective(assigned)
        assigned[v] = 1
        if zero <= objective(assigned):
            assigned[v] = 0
    exterior = gauge | assigned
    pivots = {}
    for (left, right), _, members in terms:
        pay0, _ = conditional_counts(left, assigned)
        pay1, _ = conditional_counts(right, assigned)
        canonical_bank = int(pay0 > pay1)
        for p, _, swapped in members:
            pivots[p] = canonical_bank ^ swapped
    losses = [0, 0]
    for p, a, b in rows:
        if pivots[abs(p)] != (p < 0):
            continue
        x, y = exterior[abs(a)] ^ (a < 0), exterior[abs(b)] ^ (b < 0)
        if x == y:
            losses[x] += 1
    if price_both and max(losses) > pair_bound or not price_both and sum(losses) > joint_mean:
        raise ArithmeticError("raw words exceeded the conditional-expectation certificate")
    return RoundedBanks(removed, histogram, joint_mean, pair_bound, exterior, pivots,
                        tuple(losses), paired_pivots)


def received_rounded_pair(printed, budget):
    """Decode the actual signed input, find its deletion and lift the observed nonzero loss."""
    printed = tuple(printed)
    source, decorated = record_from_native(printed)
    graph = opposition_graph((a, b) for _, a, b in source.rows)
    removed = minimum_balancing_set(graph, budget)
    if removed is None:
        return None, ()
    found = round_deletion(source.rows, graph, removed)
    physical = {abs(v): abs(v) for row in printed for v in row}
    words = []
    for flip, loss in enumerate(found.losses):
        raw = found.pivots | {v: int(bit ^ flip) for v, bit in found.exterior.items()}
        word, _ = lift_literal_word(printed, source.rows, decorated, physical, raw, loss)
        words.append(word)
    return found, tuple(words)


def received_quotient_rounding(printed, budget):
    """Return the cheapest passing pair among the checked divisors, scoring both full words."""
    printed = tuple(printed)
    source, decorated = record_from_native(printed)
    lengths = sorted(block_lengths(len(source.stars)))
    winner = None
    best_key = None
    for length, quotient in full_block_quotients(source, lengths):
        graph = opposition_graph((a, b) for _, a, b in quotient.rows)
        removed = minimum_balancing_set(graph, budget)
        if removed is None:
            continue
        found = round_deletion(quotient.rows, graph, removed)
        key = (length*max(found.losses), length*sum(found.losses), length)
        if 32*key[0] < 3*len(source.rows) and (best_key is None or key < best_key):
            winner, best_key = (length, quotient, found), key
    if winner is None:
        return None
    length, quotient, found = winner
    physical = {abs(v): abs(v) for row in printed for v in row}
    words = []
    for flip, loss in enumerate(found.losses):
        exterior = {v: bit ^ flip for v, bit in found.exterior.items()}
        raw = quotient.lift_word(found.pivots | exterior)
        word, _ = lift_literal_word(printed, source.rows, decorated, physical, raw, length*loss)
        words.append(word)
    return length, found, tuple(words)
