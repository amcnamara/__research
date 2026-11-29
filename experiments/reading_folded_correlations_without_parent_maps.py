"""Construct a signed scalar table from a reported word using only anonymous complete stars."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import prod

from exterior_pair_waves_before_pivot_repair import role_rows
from identifying_left_queries_from_opposite_folded_banks import ObservedBanks, atom
from reconstructing_pauli_factors_from_received_row_planes import factors
from recover_signed_stars_from_pauli_fibers import recover
from recovering_signed_five_row_paths import recover_printed_junctions
from removing_copy_indices_from_complete_signed_stars import remove_indices
from scalar_readout_from_the_signed_pauli_copies import absolute_score, round_old_names


def pair_polynomial(stars):
    """Multilinear extension of the squared within-bank signed correlation on Boolean words."""
    mass = sum(stars.values())
    coefficients = Counter()
    for star, w in stars.items():
        for arm in star:
            count = len(arm)
            factor = F(w, mass*count*(count-1))
            for (x, y, h), (u, v, j) in combinations(arm, 2):
                sites = tuple(sorted({x, y} ^ {u, v}))
                coefficients[sites] += factor*(-1 if h != j else 1)
    return {k: v for k, v in coefficients.items() if v}


def polynomial_value(coefficients, word):
    return sum(c*prod(word[x] for x in term) for term, c in coefficients.items())


def round_polynomial(coefficients, means):
    word = dict(means)
    containing = defaultdict(list)
    for term, value in coefficients.items():
        for x in term:
            containing[x].append((tuple(y for y in term if y != x), value))
    for x in word:
        slope = sum(v*prod(word[y] for y in rest) for rest, v in containing[x])
        word[x] = 1 if slope >= 0 else -1
    return word


def from_averages(stars, even, pairs, anchor_size=5):
    observed = ObservedBanks(stars)
    identified = observed.identify(anchor_size)
    banks = []
    for w, laws in identified.values():
        if w is not None:
            banks.append([(x, y, w*p*(-1 if h else 1)) for (x, y, h), p in laws[0].items()])
    good_mass = sum(w for w, _ in identified.values() if w is not None)
    polynomial = pair_polynomial(stars)
    best_bank = best_square = None
    bank_score = square_score = -1
    for a, b in pairs:
        for sign in (1, -1):
            probe = {x: (even[a][x]+sign*even[b][x])/2 for x in even[a]}
            price = absolute_score(banks, probe)
            if price > bank_score:
                bank_score, best_bank = price, probe
            second = polynomial_value(polynomial, probe)
            if second > square_score:
                square_score, best_square = second, probe
    if best_bank is None:
        raise ValueError("missing the observed compatible axis pairs")
    linear = round_old_names(banks, best_bank)
    square = round_polynomial(polynomial, best_square)
    return linear, absolute_score(banks, linear), square, polynomial_value(polynomial, square), good_mass


def native_readout(printed, physical_word, anchor_size=5):
    clauses, _, _ = recover_printed_junctions(printed)
    axes, _ = factors(clauses, pivot_names=role_rows(clauses))
    refined = recover(clauses, axes=axes)
    unindexed = remove_indices(refined.weights)
    means = defaultdict(Counter)
    counts = Counter()
    for name, signed in refined.signed_class.items():
        old = unindexed.signed_name.get(abs(signed))
        if old is None:
            continue
        key, x = axes[name], abs(old)
        bit = physical_word[name] ^ (signed < 0) ^ (old < 0)
        means[key][x] += 1-2*bit
        counts[key, x] += 1
    even = {a: {x: F(n, counts[a, x]) for x, n in entries.items()} for a, entries in means.items()}
    pairs = set()
    for rows in refined.groups.values():
        for _, x, y in rows:
            if abs(refined.signed_class[abs(x)]) in unindexed.signed_name:
                pairs.add(tuple(sorted((axes[abs(x)], axes[abs(y)]))))
    law = Counter()
    for star, w in unindexed.weights.items():
        key = tuple(sorted(tuple(sorted(atom(x, y) for x, y in arm)) for arm in star))
        law[key] += w
    return from_averages(law, even, pairs, anchor_size)
