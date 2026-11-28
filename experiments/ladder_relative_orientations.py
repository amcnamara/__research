"""Exact importance moments for two independently oriented Ising cycles."""

import argparse
from fractions import Fraction
from itertools import product
from math import sqrt
from random import Random

from sampler_cut_mixtures import check_bridge_comparison
from sampler_local_views import clause_fails, mgg_edges, signed_clauses


def ladder_edges(length):
    cycle = [(i, (i + 1) % length) for i in range(length)]
    return cycle + [(i + length, j + length) for i, j in cycle] + [
        (i, i + length) for i in range(length)
    ]


def ladder_partition(length, t, rung_activity):
    """Periodic trace with rail disagreement odds t and rung weight rung_activity."""
    s = rung_activity
    trace = (1 + t**2) * (1 + s)
    determinant = s * (1 - t**2)**2
    previous, current = 2, trace
    for _ in range(2, length + 1):
        previous, current = current, trace * current - determinant * previous
    return current + (1 - t**2)**length * (1 + s**length)


def oriented_moment(length, t):
    free = ladder_partition(length, t, 1)
    target = ladder_partition(length, t, t)
    squared = ladder_partition(length, t, t**2)
    return free * (squared + t**length * free) / (2 * target**2)


def column_matrix(t):
    """Integer weights for two rail edges and the arriving rung."""
    p, q = t.as_integer_ratio()
    matrix = []
    for left in range(4):
        row = []
        for right in range(4):
            losses = (left ^ right).bit_count() + (right in (1, 2))
            row.append(p**losses * q**(3 - losses))
        matrix.append(row)
    return matrix


def column_powers(matrix, length):
    powers = [[[int(i == j) for j in range(4)] for i in range(4)]]
    for _ in range(length):
        previous = powers[-1]
        powers.append([[sum(previous[i][h] * matrix[h][j] for h in range(4))
                        for j in range(4)] for i in range(4)])
    return powers


def column_weights(powers, length, prefix):
    if not prefix:
        return [powers[length][i][i] for i in range(4)]
    remaining = length - len(prefix)
    return [powers[1][prefix[-1]][i] * powers[remaining][i][prefix[0]]
            for i in range(4)]


def sample_columns(length, powers, rng):
    """Draw exactly from the coupled active ladder using integer thresholds."""
    path = []
    for _ in range(length):
        weights = column_weights(powers, length, path)
        threshold = rng.randrange(sum(weights))
        for state, weight in enumerate(weights):
            threshold -= weight
            if threshold < 0:
                path.append(state)
                break
    return path


def check_by_enumeration(length, t):
    """Build P from printed clauses and Q from the four choices of row orientations."""
    mask = (1 << length) - 1
    clauses = list(signed_clauses(ladder_edges(length), 0))
    weights = [t**sum(clause_fails(word, clause) for clause in clauses)
               for word in range(1 << (2 * length))]
    total = sum(weights)
    assert len(clauses) == 6 * length
    assert total == ladder_partition(length, t, t)
    assert weights.count(1) == 2

    # Use the anchor-zero representatives of each isolated row.
    row_clauses = clauses[:2 * length]
    row_weights = {word: t**sum(clause_fails(word, c) for c in row_clauses)
                   for word in range(0, 1 << length, 2)}
    row_total = sum(row_weights.values())
    assert 2 * row_total == (1 + t)**length + (1 - t)**length

    powers = column_powers(column_matrix(t), length)
    proposal_total = moment = 0
    for top, bottom in product(row_weights, repeat=2):
        interior_mass = row_weights[top] * row_weights[bottom] / row_total**2
        orbit = [a | (b << length) for a in (top, mask ^ top)
                for b in (bottom, mask ^ bottom)]
        orbit_mass = sum(weights[word] for word in orbit)
        for word in orbit:
            probability = weights[word] / total
            proposal = interior_mass * weights[word] / orbit_mass
            proposal_total += proposal
            moment += probability**2 / proposal
            path = []
            coupled_probability = Fraction(1)
            for i in range(length):
                state = ((word >> i) & 1) + 2 * ((word >> (length + i)) & 1)
                choices = column_weights(powers, length, path)
                coupled_probability *= Fraction(choices[state], sum(choices))
                path.append(state)
            assert coupled_probability == probability
    assert proposal_total == 1
    assert moment == oriented_moment(length, t)
    return len(weights)


def growth_base(t):
    """Numerical illustration only; the finite moments use exact arithmetic."""
    a = 1 + t*t
    b = 2*t

    def perron(s):
        return (a * (1 + s) + sqrt(a*a*(1 - s)**2 + 4*b*b*s)) / 2

    return perron(1) * perron(t*t) / perron(t)**2


def check_selector_costs():
    """Count minority cuts with edge multiplicities and a five-clause work budget."""
    tested = 0
    for side in (3, 4):
        size = side**2
        edges = mgg_edges(side)
        for mask in range(1, 1 << size):
            flipped = mask.bit_count()
            if 2 * flipped > size:
                continue
            cut = sum(((mask >> i) ^ (mask >> j)) & 1 for i, j in edges)
            if flipped == 1:
                assert cut >= 4
                assert 2 * cut - 5 >= 3
            # Thirteen repetitions meet J h - 5 >= 1 at h = (8 - 5 sqrt(2))/2.
            assert 13 * cut - 5 * flipped >= flipped
            tested += 1
    return tested


def check_physical_constants():
    penalty_max = Fraction(1, 2**96)
    bridge_multiplier = Fraction(101, 100)**2
    assert bridge_multiplier < 2
    assert bridge_multiplier - 1 / bridge_multiplier < Fraction(1, 20)
    upper_max = 2 * penalty_max
    assert upper_max <= Fraction(1, 128) and 2 * upper_max <= Fraction(1, 8)
    assert upper_max + 64 / (1 - 64 * upper_max) < 129
    assert Fraction(3, 10) + 4 * (16 * 129 + 8) * penalty_max < Fraction(1, 2)
    assert 2 / (1 + penalty_max)**2 >= Fraction(3, 2)

    # Compare actual periodic traces to the upper bound used for the all-ones event.
    for z in (Fraction(1, 8), Fraction(1, 1000), 2 * upper_max):
        for length in (3, 4, 5, 16, 31):
            assert ladder_partition(length, z, z) <= 4 * (1 + 2 * z**2)**length


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dimacs", type=int, metavar="K", help="print the periodic ladder CNF")
    parser.add_argument("--sample", type=int, metavar="K", help="draw one coupled active word")
    parser.add_argument("--odds", type=Fraction, default=Fraction(1, 4))
    parser.add_argument("--seed", type=int)
    args = parser.parse_args()
    if not 0 < args.odds < 1:
        parser.error("choose disagreement odds strictly between zero and one")
    if args.dimacs is not None and args.sample is not None:
        parser.error("choose a single output mode")
    if any(k is not None and k < 3 for k in (args.dimacs, args.sample)):
        parser.error("a simple periodic ladder needs at least three columns")
    if args.dimacs is not None:
        clauses = list(signed_clauses(ladder_edges(args.dimacs), 0))
        print(f"p cnf {2 * args.dimacs} {len(clauses)}")
        for clause in clauses:
            print(*clause, 0)
        return
    if args.sample is not None:
        powers = column_powers(column_matrix(args.odds), args.sample)
        path = sample_columns(args.sample, powers, Random(args.seed))
        print("".join(str(state & 1) for state in path))
        print("".join(str(state >> 1) for state in path))
        return

    cases = sum(check_by_enumeration(k, t) for k in range(3, 7)
                for t in (Fraction(1, 8), Fraction(1, 4), Fraction(1, 2)))
    print(f"Exact target, orientation proposal and coupled sampler checked on {cases} weighted words.")
    print(f"k=3, t=1/4: C = {oriented_moment(3, Fraction(1, 4))}")
    print(f"k=64, t=1/4: C = {float(oriented_moment(64, Fraction(1, 4))):,.6f}")
    print(f"Asymptotic base at t=1/4: {growth_base(0.25):.12f}")
    check_physical_constants()
    print(f"Checked {check_selector_costs()} selector cuts, {check_bridge_comparison()} exact"
          " physical ring comparisons, and the rational constants in the physical bound.")


if __name__ == "__main__":
    main()
