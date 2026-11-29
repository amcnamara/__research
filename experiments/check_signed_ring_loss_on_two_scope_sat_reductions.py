"""Check the literal two-plus-three printer, original loss decoder and its physical witnesses."""

from collections import Counter, defaultdict
from random import Random

from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source, false
from check_original_sat_bits_in_repeated_bank_signatures import native_samples
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from independent_separating_parities_for_two_scope_sat import read_scopes


def loss(rows, word):
    return sum(false(row, word) for row in rows)


def verify_all_local_roundings():
    total = tight_two = 0
    for d in range(2, 6):
        full = (1 << d)-1
        for x in range(1 << d):
            following = (x >> 1) | ((x & 1) << (d-1))
            for y in range(1 << d):
                link = (y & ~following).bit_count()
                incoherent = (x, y) not in ((0, 0), (full, full))
                for positive in range(1 << d):
                    bad_branch = (positive & ~y) | (~positive & x)
                    for nominations in range(1 << d):
                        positives = (nominations & positive).bit_count()
                        negatives = nominations.bit_count()-positives
                        missed = min(positives, negatives) if incoherent else (negatives if x else positives)
                        actual = ((x & ~y) | (nominations & bad_branch)).bit_count() + link
                        assert missed <= max(1, d//2)*actual
                        tight_two += actual == 1 and missed == 2
                        total += 1
    assert tight_two > 0
    return total, tight_two


def scopes(rows):
    groups = defaultdict(list)
    for row in rows:
        ordered = sorted(row, key=abs)
        groups[tuple(abs(v)-1 for v in ordered)].append(sum((v < 0) << k for k, v in enumerate(ordered)))
    return list(groups.items())


def cells():
    rng = Random(799123)
    old_no = contradictory_source()
    old_yes = list(old_no)
    old_yes[12] = (1, 2, 3)
    results = []
    topologies = []
    for old in (old_no, old_yes):
        system = encode(old)
        rows = system.rows
        assert len(rows) == len(set(rows)) == 20*len(old)
        totals, _, incidence = read_scopes(Counter(rows))
        assert all(len(set.union(*(incidence[v] for v in s))-{s}) == 3 for s in totals)
        topologies.append(set(totals))
        marks = Counter(tuple(sorted(t)) for t in incidence.values())
        assert max(marks.values()) == 1
        assert len(incidence) == 12*len(old)
        optimum = min_native = len(old)
        perturbed = 0
        for w in range(1 << 9):
            bits = {v: w >> (v-1) & 1 for v in range(1, 10)}
            lifted = system.extend(bits)
            f = loss(old, bits)
            assert loss(rows, lifted) == f and system.decode(lifted) == bits
            optimum = min(optimum, f)
            if f <= min_native:
                min_native, best = f, lifted
            for _ in range(2):
                trial = dict(lifted)
                for v in rng.sample(sorted(trial), rng.randrange(1, 12)):
                    trial[v] ^= 1
                assert loss(old, system.decode(trial)) <= 2*loss(rows, trial)
                perturbed += 1
        for _ in range(300):
            trial = {v: rng.randrange(2) for v in incidence}
            assert loss(old, system.decode(trial)) <= 2*loss(rows, trial)
            perturbed += 1
        assert optimum == int(old == old_no) == min_native
        native = None
        if optimum == 0:
            n = len(incidence)
            available = {j*n+(v-1): b for j in range(2) for v, b in best.items()}
            native = native_samples(scopes(rows), available, n, 16, 896)
        results.append((len(incidence), len(totals), len(rows), 512, perturbed, optimum, native))
    assert topologies[0] == topologies[1]
    return results


if __name__ == "__main__":
    print("Exhaustive signed variable-ring patterns and attained one-to-two local losses",
          verify_all_local_roundings())
    print("Common simple scope graph on YES and NO, raw extensions, roundings and physical YES scores", cells())
