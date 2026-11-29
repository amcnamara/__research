"""Exact small-group controls for drawing from a sampled left coset."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from random import Random

from learning_a_uniform_affine_hull import draw_from_learned_set


class PermutationGroup:
    """Index permutations lexicographically, with multiplication acting right to left."""

    def __init__(self, degree, even_only=False):
        words = []
        for word in permutations(range(degree)):
            inversions = sum(a > b for i, a in enumerate(word) for b in word[i + 1:])
            if not even_only or inversions % 2 == 0:
                words.append(word)
        self.N = len(words)
        self.product = [
            [words.index(tuple(p[i] for i in q)) for q in words] for p in words
        ]
        self.inverses = [row.index(0) for row in self.product]

    def multiply(self, x, y):
        return self.product[x][y]

    def inverse(self, x):
        return self.inverses[x]

    def generated(self, generators):
        return self._closure(frozenset(generators))

    @lru_cache(maxsize=None)
    def _closure(self, generators):
        subgroup = {0}
        queue = [0]
        while queue:
            x = queue.pop()
            for g in generators:
                y = self.multiply(x, g)
                if y not in subgroup:
                    subgroup.add(y)
                    queue.append(y)
        return frozenset(subgroup)

    def contains(self, subgroup, x):
        return x in subgroup

    def subgroup_size(self, subgroup):
        return len(subgroup)

    def subgroup_draw(self, subgroup, rng):
        return sorted(subgroup)[rng.randrange(len(subgroup))]

    def ambient(self, rng):
        return rng.randrange(self.N)

    def left_coset(self, a, subgroup):
        return frozenset(self.multiply(a, h) for h in subgroup)


def subsets(n):
    for mask in range(1, 1 << n):
        yield frozenset(i for i in range(n) if mask & (1 << i))


def enumerate_cosets(group):
    # This oracle tests closure of each possible subset directly.
    subgroups = [s for s in subsets(group.N)
                 if 0 in s and all(group.multiply(x, y) in s for x in s for y in s)]
    cosets = {group.left_coset(a, h) for a in range(group.N) for h in subgroups}
    return subgroups, cosets


def check_generated(group, cosets):
    comparisons = 0
    for reports in subsets(group.N):
        expected = frozenset.intersection(*(s for s in cosets if reports <= s))
        for a in reports:
            subgroup = group.generated(group.multiply(group.inverse(a), x) for x in reports)
            assert group.left_coset(a, subgroup) == expected
            comparisons += 1
    return comparisons


def spanned_law(group, target, a, count):
    """Integer probabilities, before division by len(target)**count."""
    initial = group.generated(())
    transitions = {}
    for h in enumerate_cosets(group)[0]:
        transitions[h] = [group.generated((*h, group.multiply(group.inverse(a), x)))
                          for x in target]
    law = {initial: 1}
    for _ in range(count):
        updated = Counter()
        for h, mass in law.items():
            for expanded in transitions[h]:
                updated[expanded] += mass
        law = updated
    assert sum(law.values()) == len(target)**count
    return {group.left_coset(a, h): weight for h, weight in law.items()}


class ExactChoices:
    def __init__(self, choices):
        self.choices = iter(choices)

    def randrange(self, stop):
        bound, index = next(self.choices)
        assert stop == bound and 0 <= index < stop
        return index

    def done(self):
        assert next(self.choices, None) is None


class FixedCoset:
    """Feed one known nested pair to the generic control and expose its coin calls."""

    def __init__(self, group, target, learned):
        self.group = group
        self.N = group.N
        self.target = target
        self.learned = learned

    def learn(self, rng):
        return self.learned

    def escape(self, flat, rng):
        return flat != self.target

    def license(self, flat, x, rng):
        return x in self.target and rng.randrange(2) == 0

    def flat_size(self, flat):
        return len(flat)

    def in_flat(self, flat, x):
        return x in flat

    def flat_draw(self, flat, rng):
        return sorted(flat)[rng.randrange(len(flat))]

    def ambient(self, rng):
        return self.group.ambient(rng)


def check_engine_paths(group, target, flat):
    sampler = FixedCoset(group, target, flat)
    if flat == target:
        cases = [([(len(flat), i)], x) for i, x in enumerate(sorted(flat))]
    else:
        x = min(flat)
        other = min(target - flat)
        # Trigger, license x, select its 1/|flat| correction.
        common = [(2, 0), (6, x), (2, 0), (len(flat), 0)]
        cases = [
            (common + [(4, 3)], x),  # 6/8 thinning misses
            (common + [(4, 0), (6, other), (2, 1)], x),
            (common + [(4, 0), (6, other), (2, 0), (6, other), (2, 0)], other)
        ]
    for choices, expected in cases:
        tape = ExactChoices(choices)
        assert draw_from_learned_set(sampler, tape) == expected
        tape.done()
    return len(cases)


def check_residual(group, cosets, learning_draws, detector_draws):
    N = group.N
    bits = (N - 1).bit_length()
    thinning = Fraction(N, 1 << bits)
    assert thinning == Fraction(3, 4)
    pairs = atoms = paths = spans = 0
    for target in cosets:
        flats = [flat for flat in cosets if flat <= target]
        # Every target reference is possible under a uniform guide on the target.
        for reference in target:
            law = spanned_law(group, target, reference, learning_draws)
            denominator = len(target)**learning_draws
            assert set(law) == {f for f in flats if reference in f}
            for x in range(N):
                marked = Fraction(sum(v for f, v in law.items() if x in f), denominator)
                if x in target:
                    assert marked >= Fraction(3, 4)
                    license_mass = marked * (Fraction(1, 2) / marked)
                    assert license_mass == Fraction(1, 2)
                else:
                    assert marked == 0
                spans += 1
        for flat in flats:
            escape = 1 - Fraction(len(flat), len(target))**detector_draws
            if flat == target:
                assert escape == 0
                no_trigger = Fraction(1)
            else:
                assert escape >= Fraction(3, 4)
                trigger = escape * (Fraction(1, 2) / escape)
                no_trigger = (1 - trigger)**(bits + 1)
                assert no_trigger == Fraction(1, 16)
            short = [Fraction(x in flat, len(flat)) for x in range(N)]
            if no_trigger < 1:
                accepted = []
                for x in range(N):
                    # Sum over raw y independently; the group size differs from 2**bits.
                    rejected = sum(Fraction(y in target, 2*N) for y in range(N))
                    rejected *= thinning * Fraction(x in flat, len(flat))
                    accepted.append(Fraction(x in target, 2*N) * (1 - rejected))
                normalizer = sum(accepted)
                assert normalizer == Fraction(len(target), 2*N) * (1 - no_trigger)
                long = [mass / normalizer for mass in accepted]
            else:
                long = short
            for x in range(N):
                actual = no_trigger * short[x] + (1 - no_trigger) * long[x]
                assert actual == Fraction(x in target, len(target))
            paths += check_engine_paths(group, target, flat)
            pairs += 1
            atoms += N
    return pairs, atoms, paths, spans


def check_production_flats(group, cosets):
    from learning_a_uniform_affine_hull import LearnedGroupCoset

    tested = 0
    for target in cosets:
        reports = sorted(target)
        sampler = LearnedGroupCoset(group, 1, lambda r: reports[r.randrange(len(reports))])
        # Fix each reference. Have the learning batch see the whole coset.
        for origin in range(len(reports)):
            indices = [origin] + list(range(len(reports)))
            indices += [origin] * (sampler.learning_draws - len(reports))
            tape = ExactChoices([(len(reports), i) for i in indices])
            flat = sampler.learn(tape)
            tape.done()
            assert sampler.flat_size(flat) == len(target)
            assert {x for x in range(group.N) if sampler.in_flat(flat, x)} == target
            outputs = set()
            for i in range(len(target)):
                tape = ExactChoices([(len(target), i)])
                outputs.add(sampler.flat_draw(flat, tape))
                tape.done()
            assert outputs == target
            tested += 1
    return tested


def check_production_correction(group, reports, target):
    from learning_a_uniform_affine_hull import LearnedGroupCoset

    sampler = LearnedGroupCoset(group, 1, lambda r: reports[r.randrange(2)])
    # The learned coset is one point. Escape on the second guide atom.
    choices = [(2, 0)] * (sampler.learning_draws + 1) + [(2, 1), (2, 0)]
    # Every fresh license sees both generating points and thins on the first coin.
    licensed = [(2, 1)] + [(2, 0)] * (sampler.license_draws - 1) + [(2, 0)]
    origin = reports[0]
    outside = min(target - set(reports)) if len(target) > 2 else reports[1]
    choices += [(group.N, origin)] + licensed + [(1, 0), (4, 0)]
    choices += [(group.N, outside)] + licensed  # fresh licensed y rejects origin
    choices += [(group.N, outside)] + licensed
    tape = ExactChoices(choices)
    assert sampler.draw(tape) == outside
    tape.done()


def check_public_draws(group, subgroups, cosets, rng):
    from learning_a_uniform_affine_hull import LearnedGroupCoset

    # Pick a translated nonnormal subgroup; accidentally using H*a changes this set.
    size = 2 if group.N == 6 else 3
    target = next(group.left_coset(a, h) for h in subgroups if len(h) == size
                  for a in range(group.N)
                  if group.left_coset(a, h) != {group.multiply(g, a) for g in h})
    assert 0 not in target
    reports = sorted(target)[:2]  # Two distinct reports generate the order-three coset.
    check_production_correction(group, reports, target)
    weight = tuple(reports + reports[:1])
    sampler = LearnedGroupCoset(group, 1, lambda r: weight[r.randrange(len(weight))])
    draws = [sampler.draw(rng) for _ in range(36)]
    assert set(draws) == target

    # In the full nonabelian target use a guide missing at least half its points.
    full = frozenset(range(group.N))
    sparse = next(s for s in subsets(group.N) if 0 in s and len(s) == 3
                  and group.generated(s) == full)
    assert all(len(sparse - f) >= 1 for f in cosets if f != full)
    reports = sorted(sparse)
    sampler = LearnedGroupCoset(group, 1, lambda r: reports[r.randrange(3)])
    draws = [sampler.draw(rng) for _ in range(36)]
    assert set(draws) <= full and set(draws) - sparse
    return 72, sampler


def main():
    s3 = PermutationGroup(3)
    a4 = PermutationGroup(4, even_only=True)
    rng = Random(810409)
    generation = draws = learned_flats = 0
    for group, sizes, expected_cosets in (
            (s3, {1: 1, 2: 3, 3: 1, 6: 1}, 18),
            (a4, {1: 1, 2: 3, 3: 4, 4: 1, 12: 1}, 50)):
        subgroups, cosets = enumerate_cosets(group)
        assert Counter(map(len, subgroups)) == sizes and len(cosets) == expected_cosets
        generation += check_generated(group, cosets)
        learned_flats += check_production_flats(group, cosets)
        count, sampler = check_public_draws(group, subgroups, cosets, rng)
        draws += count
        if group is s3:
            stats = check_residual(s3, cosets, sampler.learning_draws, sampler.detector_draws)
    pairs, atoms, paths, spans = stats
    print(f"{generation} referenced group closures on {18 + 50} left cosets, "
          f"{pairs} nested S3 flags, {atoms} residual mixture atoms, {spans} span licenses, "
          f"{paths} public conditional paths, {learned_flats} production coset/reference fits, "
          f"two full production correction paths and {draws} default S3/A4 draws")


if __name__ == "__main__":
    main()
