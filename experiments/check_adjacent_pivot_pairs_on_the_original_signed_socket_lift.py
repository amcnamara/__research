"""Test recovery of the hidden signed clone quotient from paired full pivot stars."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from random import Random

from check_interpolation_on_oppositely_marked_folded_socket_lifts import FoldedLift
from check_signed_closure_on_the_actual_regular_socket_lift import reduced_log
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from repeated_star_parities_in_the_signed_socket_lift import recover
from signed_closure_and_full_scores_on_complement_paired_socket_blocks import marked_slots


def coefficient_check():
    log_degree = reduced_log(Fraction(DEGREE))[1]
    log_width = reduced_log(Fraction(120))[1]
    main = -Fraction(DEGREE, 120) + 9 + 6*log_degree
    rare = 7 + 4*log_degree + (1+log_width)*Fraction(DEGREE, 2)
    constant = (1999*main+rare)/2000
    log_coefficient = (1999*5+3-Fraction(DEGREE, 2))/2000
    assert constant < -Fraction(DEGREE, 200) and log_coefficient < -10
    return float(constant), float(log_coefficient)


def coefficient_controls():
    checks = 0
    for copies in (2, 4, 6):
        for columns in (2, 3):
            patterns = [list(combinations(range(copies), j)) for j in range(copies//2+1)]
            for counts in product(range(copies//2+1), repeat=columns):
                if not any(counts):
                    continue
                even = total = 0
                for placement in product(*(patterns[k] for k in counts)):
                    parities = [sum(i in slots for slots in placement)%2 for i in range(copies)]
                    even += all(a == b for a, b in zip(parities[::2], parities[1::2]))
                    total += 1
                assert total == prod(comb(copies, k) for k in counts)
                # Coefficient of the independent even polynomials, one per pair.
                table = {(0,)*columns: 1}
                for _ in range(copies//2):
                    following = Counter()
                    for old, mass in table.items():
                        for choices in product(range(3), repeat=columns):
                            new = tuple(a+b for a, b in zip(old, choices))
                            if sum(choices)%2 or any(a>b for a, b in zip(new, counts)):
                                continue
                            following[new] += mass * 2**choices.count(1)
                    table = following
                assert table.get(counts, 0) == even
                checks += 1
    return checks


def paired_observations(seed, pair_count=1210, *, lift=None, frame_at=None):
    """The simulator supplies signed named rows, public pivot twins and their marks."""
    if lift is None:
        lift = FoldedLift(seed)
    if frame_at is None:
        frame_at = lambda j: lift.frames[j//lift.copies]
    rng = Random(seed+90884)
    names = list(range(1, lift.names+1))
    rng.shuffle(names)
    gauge = [rng.randrange(2) for _ in names]
    rows, pairs, marks, seen = [], [], {}, set()
    for pair_index in rng.sample(range(lift.pivots//2), pair_count):
        pair = []
        for j in (2*pair_index, 2*pair_index+1):
            p = lift.names+1+len(pair)+2*len(pairs)
            pair.append(p)
            seen.add(j)
            pivot_gauge = rng.randrange(2)
            frame = frame_at(j)
            literals = []
            for slot, literal in enumerate(frame):
                site = lift.slot(j, slot)
                sign = (literal<0) ^ gauge[site]
                literals.append(names[site]*(-1 if sign else 1))
            star = [(p*(-1 if ((i>=15)^pivot_gauge) else 1),
                     literals[2*i], literals[2*i+1]) for i in range(30)]
            rng.shuffle(star)
            rows.extend(star)
            selected = [literals[i] for i in marked_slots(j)]
            marks[p] = tuple(abs(v) for v in selected), 1 ^ (sum(v<0 for v in selected)%2)
        pairs.append(pair)
    rng.shuffle(pairs)
    rng.shuffle(rows)
    return (rows, pairs, marks), (lift, names, gauge, seen)


def replay(seed):
    (rows, pairs, marks), (lift, names, gauge, _) = paired_observations(seed)
    quotient = recover(rows, pairs)
    coordinates = quotient.coordinates
    classes = Counter(coordinates[v][0] for v in names)
    assert len(classes) == len(lift.types) and set(classes.values()) == {lift.clones}
    # Audit only after recovery, with the simulator's withheld dictionary and sign changes.
    used = set()
    for offset in lift.offsets.values():
        labels = {(coordinates[names[j]][0], coordinates[names[j]][1]^gauge[j])
                  for j in range(offset, offset+lift.clones)}
        assert len(labels) == 1
        used.add(next(iter(labels))[0])
    assert len(used) == len(classes)
    grouped = {}
    for sites, target in marks.values():
        labels = [coordinates[v] for v in sites]
        key = tuple(sorted(t for t, _ in labels))
        grouped.setdefault(key, set()).add(target ^ (sum(g for _, g in labels)%2))
    return len(rows), len(pairs), len(classes), len(grouped), sum(len(b)>1 for b in grouped.values())


if __name__ == "__main__":
    print("paired 120-slot constant and log-sparsity coefficients", coefficient_check())
    print("exact signed-pool placement coefficients", coefficient_controls())
    for initial_seed in (8719, 3491, 2680):
        print("blind signed physical twins", initial_seed, replay(initial_seed), flush=True)
