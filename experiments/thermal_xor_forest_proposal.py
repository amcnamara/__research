"""Exact checks for hidden incidence forests on positive-temperature XOR outputs."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random

from cut_rank_of_projected_terminal_laws import cut_rank, symmetric_rows
from physical_cycle_wall_locations import packet
from product_weights_on_repeated_terminal_witnesses import nonsingular_minor


def bernoulli_word(rates, word):
    return prod(p if word >> i & 1 else 1 - p for i, p in enumerate(rates))


def incidence_presentation(n):
    edges = list(combinations(range(n), 2))
    entries = [(v, n + j) for j, edge in enumerate(edges) for v in edge]
    return symmetric_rows(n + len(edges), entries), edges


def forest_fibers(n):
    rows, edges = incidence_presentation(n)
    assert cut_rank(rows, n) == n - 1
    # An exterior bit is a separate diagonal entry. Either value is feasible.
    enlarged = rows + [1 << len(rows)]
    assert cut_rank(enlarged, n) == n - 1
    fibers = {}
    checks = 0
    for reserve in range(1, 1 << n):
        sites = [i for i in range(n) if reserve >> i & 1]
        hidden = sum(1 << (n + edges.index((sites[0], v))) for v in sites[1:])
        answers = []
        for word in range(1 << n):
            feasible = nonsingular_minor(rows, hidden | word)
            for exterior in (0, 1):
                assert nonsingular_minor(enlarged, hidden | word | (exterior << len(rows))) == feasible
            assert feasible == (word in {reserve ^ (1 << v) for v in sites})
            if feasible:
                answers.append(word)
            checks += 1
        fibers[reserve] = answers
    return fibers, checks


def determinant_law(rates, q, fibers):
    n = len(rates)
    law = [F(0) for _ in range(1 << n)]
    flag_rates = [p / q for p in rates]
    for flags in range(1 << n):
        sites = [i for i in range(n) if flags >> i & 1]
        flag_mass = bernoulli_word(flag_rates, flags)
        for count in range(len(sites) + 1):
            count_mass = flag_mass * comb(len(sites), count) * q**count * (1 - q)**(len(sites) - count)
            if count == len(sites):
                law[0] += count_mass
                continue
            for chosen in combinations(sites, count + 1):
                reserve = sum(1 << i for i in chosen)
                fiber = fibers[reserve]
                atom_mass = count_mass / (comb(len(sites), count + 1) * len(fiber))
                for word in fiber:
                    law[word] += atom_mass
    return law


def closed_law(rates, q):
    no_zeros = prod(1 - p * (1 - q) / q for p in rates)
    recovery = [p * (1 - q) / (q * (1 - p)) for p in rates]
    law = []
    for word in range(1 << len(rates)):
        missing = prod(1 - chance for i, chance in enumerate(recovery) if not word >> i & 1)
        weight = bernoulli_word(rates, word) * (1 - missing)
        law.append(weight + (no_zeros if word == 0 else 0))
    return law


def translations_and_joint_law():
    masks = (0, 3, 5, 6)
    n, group_size = 8, 4
    fibers, _ = forest_fibers(group_size)
    q = F(4, 5)
    eps = 1 - q
    recovery = (eps / q)**2
    pointwise = (1 - F(2, len(masks))) * recovery**2
    moment = F(0)
    envelope = F(1)
    atom_checks = total_words = 0
    for exterior, ext_mass in enumerate((F(2, 7), F(5, 7))):
        rates = ([F(1, 5), F(1, 2), F(2, 3), F(3, 4), F(4, 5), F(2, 5), F(1, 2), F(1, 4)]
                 if exterior == 0 else [F(1, 4), F(4, 5), F(1, 3), F(3, 5)] * 2)
        laws = []
        for mask in masks:
            groups = []
            for start in range(0, n, group_size):
                ps = rates[start:start + group_size]
                translated = [1 - p if mask >> i & 1 else p for i, p in enumerate(ps)]
                direct = determinant_law(translated, q, fibers)
                assert direct == closed_law(translated, q) and sum(direct) == 1
                groups.append([direct[w ^ mask] for w in range(1 << group_size)])
                atom_checks += len(direct)
            laws.append(groups)
        for w in range(1 << n):
            pieces = (w & 15, w >> 4)
            safe = sum(all((block ^ mask) != 15 for block in pieces) for mask in masks)
            assert safe >= len(masks) - 2
            p = bernoulli_word(rates, w)
            proposal = sum(prod(group[block] for group, block in zip(groups, pieces))
                           for groups in laws) / len(laws)
            assert proposal >= pointwise * p
            moment += ext_mass * p**2 / proposal
            envelope = max(envelope, p / proposal)
            total_words += 1
    assert 1 <= moment <= envelope <= 1 / pointwise
    return atom_checks, total_words, moment, envelope


def physical_conditionals():
    # Two XOR differences with adjacent parents. Inspect their physical output
    # conditional at fixed source, gates, selectors and ternary endpoint spins.
    rng = Random(241129)
    comparisons = 0
    for copies, repetitions, exteriors in ((2, 1, 16), (2, 2, 16), (24, 1, 2)):
        n = 2 * copies
        edge_bound = F(342, 341)**(17 * repetitions)
        for _ in range(exteriors):
            parents = [rng.randrange(2) for _ in range(3)]
            selectors = [[rng.randrange(2) for _ in range(5)] for _ in range(n)]
            gates = [[rng.randrange(2) for _ in range(4)] for _ in range(n)]
            spins = [[(rng.randrange(3), rng.randrange(3)) for _ in range(21 * repetitions)]
                     for _ in range(n)]

            def physical_weight(word):
                weight = 1
                for i in range(n):
                    out = (word >> i) & 1
                    left, right = parents[i // copies:i // copies + 2]
                    controls = [selectors[i][0] or not out]
                    for j, (a, b) in enumerate(product(range(2), repeat=2)):
                        controls.extend(packet(selectors[i][j + 1], gates[i][j],
                                               out != (1 ^ a ^ b), left != a or right != b))
                    controls = [c for c in controls for _ in range(repetitions)]
                    weight *= prod(341 + (u == c * v) for c, (u, v) in zip(controls, spins[i]))
                return weight

            base = physical_weight(0)
            odds = [F(physical_weight(1 << i), base) for i in range(n)]
            assert all(1 / edge_bound <= value <= edge_bound for value in odds)
            words = range(1 << n) if n <= 4 else [rng.getrandbits(n) for _ in range(12)]
            for word in words:
                expected = prod(o for i, o in enumerate(odds) if word >> i & 1)
                assert F(physical_weight(word), base) == expected
                comparisons += 1
    return comparisons


if __name__ == "__main__":
    minors = sum(forest_fibers(n)[1] for n in range(1, 7))
    atoms, joint, moment, envelope = translations_and_joint_law()
    conditionals = physical_conditionals()
    print(f"Verified {minors:,} incidence-tree minor tests with both exterior-bit values.")
    print(f"Verified {atoms} translated atoms, {joint} joint words and {conditionals} physical ratios.")
    print(f"Eight-site conditional mixture has C={float(moment):.8f} and D={float(envelope):.8f}.")
