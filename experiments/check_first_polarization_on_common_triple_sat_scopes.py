"""True repeated triple questions, folded right translations and coherent group copying."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from affine_heat_bath_on_received_signed_marks import PENALTY
from check_interpolation_on_oppositely_marked_folded_socket_lifts import FoldedLift
from check_two_word_flux_at_folded_sat_polarization import log_bounds
from first_polarized_fill_on_received_folded_socket_marks import score_at_stop
from signed_closure_and_full_scores_on_complement_paired_socket_blocks import marked_slots


CORNERS = tuple(range(5))
TRUTH_POINTS = ((7, 7), (5, 6), (6, 5), (5, 5))


def old_questions():
    clauses = {}
    occurrences = Counter()
    for replica, block, corner in product(range(2), range(3), CORNERS):
        names = [1+3*(3*replica+block)+j for j in range(3)]
        row = tuple(-v if corner>>j & 1 else v for j, v in enumerate(names))
        assert any(v > 0 for v in row)
        clauses[replica, block, corner] = row
        occurrences.update(map(abs, row))
    assert len(clauses) == len(set(clauses.values())) == 30
    assert set(occurrences.values()) == {5}
    fibers = defaultdict(Counter)
    for b0, b1, c0, c1 in product(range(3), range(3), CORNERS, CORNERS):
        for a, b in product(clauses[0,b0,c0], clauses[1,b1,c1]):
            fibers[abs(a), abs(b)][c0, c1] += 1
    assert len(fibers) == 81
    assert all(len(counts) == 25 and set(counts.values()) == {1} for counts in fibers.values())
    return len(fibers), sum(c.total() for c in fibers.values())


def translated_pair_prices(random_seed):
    """Soft answers on four actual points of each 49-entry chart, exactly folded."""
    rng = Random(random_seed)
    chart_tables = []
    samples = 0
    for c, e in product(CORNERS, repeat=2):
        assert all(a != c and b != e for a, b in TRUTH_POINTS)
        # Units of 1/10; the first fixture follows the common satisfying point.
        table = [8*(-1)**(g&1) if random_seed == 0 else rng.randrange(-10, 11)
                 for g in range(8)]
        table.extend(-table[15-g] for g in range(8, 16))
        n = sum(x*x for x in table)
        ac = [sum(x*table[g^shift] for g, x in enumerate(table)) for shift in range(16)]
        assert ac[0] == n and all(abs(v) <= n for v in ac)
        samples += 16*16
        chart_tables.append((n, ac))
    s = F(sum(n for n, _ in chart_tables), 25*16*100)
    advantage = 0
    local = 0
    for left, right in product(range(3), repeat=2):
        projection = [((a>>left)&1)+2*((b>>right)&1) for a, b in TRUTH_POINTS]
        banks = []
        for f in range(16):
            # At the forced sites g2=-g1; elsewhere the flip chance is 1/8.
            forced = sum(1<<i for i, p in enumerate(projection) if (f>>p)&1)
            corr = 0
            denom = 8**(4-forced.bit_count())
            for shift in range(16):
                if forced & ~shift:
                    continue
                weights = 7**(4-shift.bit_count())
                corr += weights*sum(ac[shift] for _, ac in chart_tables)
            bank = F(corr, denom*25*16*100)
            assert abs(bank) <= s
            banks.append(bank)
            local += 1
        advantage -= sum(banks[f]*banks[15-f] for f in range(16))
    advantage /= 9*16
    assert abs(advantage) <= s*s
    if random_seed == 0:
        assert s == F(16, 25) and advantage == F(3, 4)*s*s
    return s, advantage, local, samples


def constants():
    err = F(1, 2**40)
    single = err + err/(1-err) + 4*err/(1-err) + 2*err
    # TV of two independent bank rows with a common pivot is at most 5*single.
    tv = 5*single + F(6, 2**42) + 4*err
    assert 2*tv < F(1, 10**7)
    assert F(1206, 1000)*(1-err)/(1+err) > F(1205, 1000)
    perturb = F(1, 10**7)
    assert F(39, 100)*(F(1, 2500)+perturb)+perturb < F(2, 5)*F(1, 2500)
    assert F(358, 1000)+perturb < F(39, 100)
    assert F(39, 100)**2-3*perturb > F(152, 1000)
    native_bound = F(5464125, 917504)*(1-F(152, 1000))/2 + F(1, 10000)
    assert native_bound < F(253, 100)
    d = 59522
    a = 1-PENALTY
    q = a/(2-a)
    beta = -log_bounds(PENALTY)[0]
    s = F(1, 2500)
    advantage = F(359, 1000)*s + 2*perturb
    base = d*(beta*(F(1, 2)+F(8, 10**7))+log_bounds(1-a/2)[1])
    assert base + d*q*advantage - s/2 < -F(1, 100000)
    assert a*(1+err)/15 < F(3, 10**6) and a < F(42, 10**6)
    measured = advantage + 8*F(3, 10**6) + 2*F(42, 10**6) + F(1, 10000)
    assert (1-measured)/2 > F(4998, 10000)
    assert F(85, 100)-4*(F(1, 2)-F(4998, 10000)) > F(8491, 10000)
    return float(tv), float(native_bound)


def make_coherent(terms, means):
    """Fix one type at a time, retaining its signed expected quartet score."""
    values = dict(means)
    incident = defaultdict(list)
    for weight, names in terms:
        assert len(names) == len(set(names)) == 4
        for v in names:
            incident[v].append((weight, tuple(t for t in names if t != v)))
    for v in values:
        coeff = sum(weight*prod(values[t] for t in others) for weight, others in incident[v])
        values[v] = 1 if coeff >= 0 else -1
    return values


def transplanted_word():
    lift = FoldedLift(7593)
    terms = []
    for k, frame in enumerate(lift.frames):
        for address in range(225):
            lits = [frame[i] for i in marked_slots(address)]
            count = lift.copies//225 + ((address-k*lift.copies)%225 < lift.copies%225)
            target = 1 if sum(v < 0 for v in lits)%2 else -1
            terms.append((count*target, tuple(map(abs, lits))))
    # Transport a noncoherent donor table to a relabelled target, including gauge signs.
    rng = Random(4159)
    labels = list(lift.types)
    rng.shuffle(labels)
    rename = dict(zip(lift.types, labels))
    gauge = {t: rng.choice((-1, 1)) for t in lift.types}
    donor = {t: F(4, 5)*gauge[t] for t in lift.types}
    translated = {rename[t]: donor[t]*gauge[t] for t in lift.types}
    relocated = [(w, tuple(rename[t] for t in names)) for w, names in terms]
    score = lambda v: sum(w*prod(v[t] for t in names) for w, names in relocated)/lift.pivots
    before = score(translated)
    result = make_coherent(relocated, translated)
    after = F(sum(w*prod(result[t] for t in names) for w, names in relocated), lift.pivots)
    assert F(15, 100) < before <= after
    assert {result[rename[t]] for t in lift.types} == {1}
    raw = sum(((1<<lift.clones)-1)<<lift.offsets[t] for t in lift.types if result[rename[t]] < 0)
    for j in (2, lift.copies+379, 3*lift.copies+473):
        lift.equation(j, j%225)
    scores, physical = score_at_stop(lift, raw, {2, lift.copies+379, 3*lift.copies+473}, 12253)
    assert 16*max(scores) < 45*lift.pivots
    return float(before), float(after), scores, physical


if __name__ == "__main__":
    print("left questions and ordered signed source incidences", old_questions())
    print("group total-variation and coherent native bounds", constants())
    for seed in (0, 921, 29211):
        print("actual four-point responses in 25 complete charts", seed, translated_pair_prices(seed))
    print("copied signed quartet score, coherent score, both native scores, physical clauses",
          transplanted_word())
