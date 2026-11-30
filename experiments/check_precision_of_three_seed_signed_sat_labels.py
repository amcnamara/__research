"""Check folded parity seeds, actual signed supports and the two-sided trim threshold."""

from fractions import Fraction as Q
from itertools import product

from charged_quartet_cuts_on_expanding_sat_sources import closest_scope_choices, majority_word
from check_reconstructed_left_questions_and_original_clauses import faces
from check_signed_sat_domains_after_support_erasure import erased_one_round, supported_native
from reading_folded_sat_domains_after_support_erasing_trims import three_seed_relations, three_seed_words
from recovering_original_clauses_from_repeated_query_evaluations import recover_original


def verify_assignments(local, words):
    for choices, word in words.items():
        for arms, side in zip(local, choices, strict=True):
            assert all(word[a] ^ word[b] == 1 ^ h for a, b, h in arms[side])


def two_round_cycle():
    # Prefix masks around one folded cycle. An optional label can be the sole unflipped
    # entry; wrapping to the complement reverses the demand on the final edge.
    domain = list(product(range(1, 8), range(7)))
    queries = list(product(range(3), range(4)))
    local = []
    labels = [tuple(int(((a >> j & 1) + 2*(b >> j & 1)) == target)
                    for j, target in queries) for a, b in domain]
    for i in range(len(queries)):
        local.append([[(k, (k+1) % len(domain), int(k+1 < len(domain)))
                       for k in range(len(domain)) if labels[k][i] != side]
                      for side in (0, 1)])
    words = three_seed_words(set(range(len(domain))), local)
    assert words.keys() == set(labels) and len(words) == 49
    verify_assignments(local, words)
    # Incomplete observations can give different extension witnesses for each vote.
    # Force a five-edge frustrated cycle only when all five forced votes are taken.
    cycle = [[[(i, (i+1) % 5, int(i != 4))], [(5, 6, 0), (5, 6, 1)]]
             for i in range(5)]
    assert three_seed_words(set(range(7)), cycle) == {}
    return len(local), len(words)


def parity_trim():
    noise = Q(1, 32)
    rho = Q(1, 64)
    expected = 2 * noise * (1-noise)
    erasures = 0
    for hole, local in enumerate(faces()):
        points = (hole ^ 1, hole ^ 2, hole ^ 3)
        support = sum(1 << v for v in points)
        truth = lambda name: ((name-1) & support).bit_count() % 2
        changed = []
        full = 255 ^ (1 << hole)
        for j, arms in enumerate(local):
            chosen = (hole >> j) & 1
            kept = [set(edges) for edges in arms]
            bad = {(a, b, h) for a, b, h in kept[chosen] if truth(a) ^ truth(b) != 1 ^ h}
            kept[chosen] -= bad
            erasures += len(bad)
            optional = sum(1 << y for y in range(8) if y != hole and (y >> j & 1) != chosen)
            mass = Q(0)
            for a, b, h in bad:
                diff = (a-1) ^ (b-1) ^ (full if h else 0)
                count = (diff & optional).bit_count()
                # Two possible starting names per unordered proper folded record.
                mass += Q(2, 64) * noise**count * (1-noise)**(optional.bit_count()-count)
            assert mass == (expected if (support & optional).bit_count() == 2 else 0)
            assert (1+rho)*mass/5 < 2*rho - (1+rho)*noise**3
            changed.append(kept)
        sites = {v for arm in local[0] for edge in arm for v in edge[:2]}
        before = three_seed_words(sites, local)
        after = three_seed_words(sites, changed)
        assert len(before) == 7 and len(after) == 8
        assert tuple(hole >> j & 1 for j in range(3)) in after.keys() - before.keys()
        verify_assignments(changed, after)
    return erasures


def registered_prices():
    delta = Q(1, 2**25)
    # For u>=4 the collision term decreases even after each multiplication by 5.
    assert 5*delta**(2*3**4) < 1
    for u in range(4, 25):
        # Bound 5^u c by its first value to avoid astronomical exponents.
        rho = delta**2 / (16 * 5**u)
        xi = 5**4 * delta**81 + 5**u * 2*rho/(1-rho)
        assert 4*xi < delta**2


def majority_repair_prices():
    """Integrate the literal majority and all three repaired dictators on one active arm."""
    trials = 0
    for noise in (Q(0), Q(1, 32), Q(1, 2**25)):
        for distinct_changes in range(4):
            excess = Q(0)
            for optional in product((0, 1), repeat=distinct_changes):
                for unflipped in product((0, 1), repeat=distinct_changes):
                    prob = Q(1, 8 * 2**distinct_changes)
                    for bit in unflipped:
                        prob *= (1-noise) if bit else noise
                    for old in product((0, 1), repeat=3):
                        new = list(old)
                        for j, (is_optional, was_spared) in enumerate(zip(optional, unflipped, strict=True)):
                            new[j] ^= is_optional & was_spared
                        majority_changed = (sum(old) >= 2) != (sum(new) >= 2)
                        mean_change = Q(sum(a != b for a, b in zip(old, new)), 3)
                        excess += prob * (majority_changed - mean_change)
                        trials += 1
            assert excess == (1-noise**distinct_changes)/8 - distinct_changes*(1-noise)/24
            assert excess >= 0
    return trials


def main():
    registered_prices()
    print("Weighted three-repair configurations", majority_repair_prices())
    print("Two-round designated equality queries and recovered labels", two_round_cycle())
    print("Signed weights and extra label on eight forbidden corners, erased edges", parity_trim())
    supports, _, removed = erased_one_round()
    relations, sets = three_seed_relations(supports)
    original = recover_original(relations, sets)
    word = majority_word(original.clauses)
    labels = closest_scope_choices(original, relations, word)
    exterior = {}
    for label, (_, words) in zip(labels, relations, strict=True):
        exterior.update(words[label])
    assert len(sets) == 25 and all(len(s) == 7 for s in sets)
    assert len(exterior) == 1600
    print("One-round removed token incidences", removed, "native words", supported_native(supports, exterior))


if __name__ == "__main__":
    main()
