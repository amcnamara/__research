"""Signed ternary clauses from proper walks on a powered Margulis graph."""

import argparse
import json
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from reading_one_affine_path_syndrome import loss
from sampler_cut_mixtures import mgg_edges


def lazy_slots(side):
    if side < 2:
        raise ValueError("side must be at least two")
    rows = [Counter() for _ in range(side * side)]
    for u, v in mgg_edges(side):
        rows[u][v] += 1
        rows[v][u] += 1
    for u, row in enumerate(rows):
        row[u] += 16 - sum(row.values())
    return rows


def path_counts(side, power=256):
    if power < 1:
        raise ValueError("power must be positive")
    slots = lazy_slots(side)
    rows = []
    for u in range(len(slots)):
        counts = Counter({u: 1})
        for _ in range(power):
            later = Counter()
            for v, ways in counts.items():
                for w, mult in slots[v].items():
                    later[w] += ways * mult
            counts = later
        rows.append(counts)
    return rows


def clause_groups(side, power=256):
    """Yield ordinary signed clauses and their integer repetition counts."""
    paths = path_counts(side, power)
    for a, row in enumerate(paths, 1):
        for mid, first_count in row.items():
            b = mid + 1
            if a == b:
                continue
            for end, second_count in paths[mid].items():
                c = end + 1
                if c == a or c == b:
                    continue
                weight = first_count * second_count
                yield (-a, -b, c), 9 * weight
                yield (a, b, c), weight


def less_frequent_literal(groups):
    """Set each variable to satisfy its less frequent printed literal."""
    counts = Counter()
    for row, multiplicity in groups:
        for literal in row:
            counts[literal] += multiplicity
    names = {abs(v) for v in counts}
    return sum(1 << (v - 1) for v in names if counts[v] < counts[-v])


def loss_curve(p):
    return (1-p) * (10*p*p - 2*p + 1) / 10


def check_constants():
    lam = F(19, 20) ** 256
    n = 100_000
    collision = F(3, n) + 2*lam + lam**2
    error = F(1, 10_000)
    assert 2*lam + collision < error
    assert 10 * 16**512 * (1-collision) >= 1000
    # The roots of the derivative lie in (0,1/4) and (5/9,13/18).
    derivative = lambda p: -30*p*p + 24*p - 3
    assert derivative(0) < 0 < derivative(F(1, 4))
    assert derivative(F(5, 9)) > 0 > derivative(F(13, 18))
    assert F(3, 4) * F(9, 10) / 10 - error > F(1, 16)
    assert min(map(loss_curve, (F(1, 4), F(8, 9)))) - error > F(1, 16)
    assert min(map(loss_curve, (F(5, 9), F(13, 18)))) - error > F(132, 1000)
    assert loss_curve(F(101, 200)) + error < F(126, 1000)
    assert loss_curve(F(99, 200)) - error > F(12, 100)
    assert (3 + F(1, 2**356))**5 < 2**8
    assert F(1, 20) + F(36, 1200) + F(8, 5) - 356*F(6, 1000) < -F(2, 5)
    assert F(1, 20) + F(36, 1200) + F(8, 5) - 356*F(12, 100) < -41
    assert F(13, 18) - F(5, 9) == F(1, 6)
    assert F(8, 9) - F(5, 9) == F(1, 3)
    assert (8*F(9, 10))**2 > 50  # 5 sqrt(2)/8 < 9/10.
    # Keep the signed literal multiplicities when widening the skipped strip.
    low, high = F(51, 100), F(19, 25)
    assert high-low == F(1, 4) and low+F(3, 8) < F(8, 9)
    assert min(map(loss_curve, (low, high))) - error >= F(12604, 100000)
    assert loss_curve(F(101, 200)) + error < F(12585, 100000)
    def two(p):
        return (9*(1-p)**3 + 21*p*p*(1-p)) / 10
    def three(p):
        return (9*p*(1-p)**2 + p**3) / 10
    assert 96**2 < 4*90*27
    assert max(9-36*p+30*p*p for p in (F(99, 200), high)) < 0
    p = F(101, 200)
    assert two(p)-3*error+F(3, 2)*(three(p)-error) > F(560, 1000)
    p = F(1, 2)
    assert two(p)+3*error+F(8, 5)*(three(p)+error)+error < F(576, 1000)
    assert F(1, 1000)+F(36, 1200)+F(16, 1000)-356*F(19, 100000) < -F(1, 50)


def check_literal_walks():
    n = 9
    slots = lazy_slots(3)
    # Independent labeled walks, with directed inverse generators and eight holds.
    direct = []
    for x, y in product(range(3), repeat=2):
        destinations = [3*x+y] * 8
        for sign, offset in product((-1, 1), (0, 1)):
            destinations.extend([3*((x+sign*(2*y+offset)) % 3)+y,
                                 3*x+(y+sign*(2*x+offset)) % 3])
        direct.append(destinations)
    assert list(map(Counter, direct)) == slots
    literal = []
    for a, choices in enumerate(direct, 1):
        for mid in choices:
            for end in direct[mid]:
                b, c = mid+1, end+1
                if len({a, b, c}) == 3:
                    literal.extend([(-a, -b, c)]*9 + [(a, b, c)])
    groups = list(clause_groups(3, 1))
    printed = Counter()
    for row, count in groups:
        printed[row] += count
    assert printed == Counter(literal)
    for word in range(1 << n):
        expected = sum(count for (a, b, c), count in printed.items()
                       if all(((word >> (abs(v)-1)) & 1) == (v < 0) for v in (a, b, c)))
        assert loss(literal, word) == expected
    # Use the theorem's actual path power with small side, and relabel/repolarize.
    power_groups = list(clause_groups(3))
    paths = path_counts(3)
    degree = 16**256
    assert all(sum(row.values()) == degree for row in paths)
    assert all(paths[a][b] == paths[b][a] for a, b in product(range(n), repeat=2))
    rng = Random(946)
    for _ in range(20):
        labels = rng.sample(range(1, n+1), n)
        signs = rng.choices((-1, 1), k=n)
        def rename(v):
            return (1 if v > 0 else -1)*signs[abs(v)-1]*labels[abs(v)-1]
        switched = [(tuple(map(rename, row)), count) for row, count in power_groups]
        rng.shuffle(switched)
        witness = less_frequent_literal(switched)
        assert all(loss([row], witness) == 0 for row, _ in switched)
    return len(literal), len(printed), 1 << n, len(power_groups), 20


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print-groups", type=int, metavar="SIDE",
                        help="write JSON lines of [signed clause, multiplicity] at power 256")
    args = parser.parse_args()
    if args.print_groups is not None:
        for group in clause_groups(args.print_groups):
            print(json.dumps(group))
    else:
        check_constants()
        print("Literal clauses, distinct rows, word scores, powered groups and recovered gauges:",
              check_literal_walks())
