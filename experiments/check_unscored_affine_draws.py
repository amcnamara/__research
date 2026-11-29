"""End-to-end sample-only controls on explicitly known tiny affine supports."""

from functools import reduce
from operator import xor
from random import Random


class SelectOuterBranch(Random):
    """Control the one initial dyadic coin; leave every subsequent choice random."""
    def __init__(self, seed, rare, denominator):
        super().__init__(seed)
        self.rare = rare
        self.denominator = denominator
        self.first = True

    def randrange(self, *args):
        if self.first:
            assert args == (self.denominator,)
            self.first = False
            return 0 if self.rare else self.denominator-1
        return super().randrange(*args)


class GuideTape:
    def __init__(self, items, shift=0):
        self.items = items
        self.shift = shift
        self.samples = []

    def __call__(self, rng):
        word = self.shift ^ self.items[rng.randrange(len(self.items))]
        self.samples.append(word)
        return word


def ordinary_draws():
    from unscored_affine_guides import UnscoredAffineGuide, sample_unscored_affine

    count = draws = 0
    fixtures = [(2, (0,), 3), (3, (1, 1, 1, 6), 4),
                (2, (0, 1, 2, 3), 2), (3, (1, 1, 2, 4, 7), 6)]
    for n, items, offset in fixtures:
        for seed in (544, 917):
            answers = []
            for shift in (0, offset):
                guide = GuideTape(items, shift)
                algorithm = UnscoredAffineGuide(n, 2, guide)
                rng = SelectOuterBranch(seed, False, algorithm.eta.denominator)
                result = sample_unscored_affine(n, 2, guide, rng)
                assert not rng.first and result in {x ^ shift for x in items}
                assert len(guide.samples) == algorithm.u * algorithm.r
                assert len(guide.samples) % 2 == 1 and result == reduce(xor, guide.samples)
                answers.append(result)
                draws += len(guide.samples)
                count += 1
            assert answers[0] ^ offset == answers[1]
    return count, draws


class FiniteRareTape:
    """Realizable coin outcomes: propose the named words, then climb the outer factory."""
    def __init__(self, denominator, size, proposals):
        self.prefix = [(denominator, 0), *((size, x) for x in proposals), (2, 0)]
        self.extra = 0

    def randrange(self, stop):
        if self.prefix:
            expected, value = self.prefix.pop(0)
            assert stop == expected
            return value
        # Upward moves in scaled_coin(2,...), then reject its continuation.
        assert stop > 1
        self.extra += 1
        return stop-1


def rare_script(n, items, proposals):
    from unscored_affine_guides import UnscoredAffineGuide, sample_unscored_affine

    count = 0
    def guide(_rng):
        nonlocal count
        word = items[count % len(items)]
        count += 1
        return word
    cert = UnscoredAffineGuide(n, 2, guide)
    tape = FiniteRareTape(cert.eta.denominator, 1 << n, proposals)
    output = sample_unscored_affine(n, 2, guide, tape)
    assert output == proposals[-1] and not tape.prefix and tape.extra > 0
    # One reference plus a full batch for each attempted support test.
    assert count == 1 + len(proposals)*cert.B
    return count


def rare_draws():
    from unscored_affine_guides import UnscoredAffineGuide, sample_unscored_affine

    # Every prescribed guide word here has positive probability. The first
    # two tapes reject a candidate outside the hidden hull. The third
    # returns 3 even though the callback can only report 0, 1, or 2.
    scripted = [rare_script(2, (3,), (1, 3)), rare_script(3, (1, 6), (0, 6)),
                rare_script(2, (0, 1, 2), (3,))]
    # Only the outer rare coin is forced in these two checks. Every nested
    # support, detection, residual-sign and factory choice runs unmodified.
    actual = []
    for n, D, items, seed in ((1, 1, (1,), 3), (1, 2, (0, 1, 1), 8)):
        count = 0
        def guide(rng):
            nonlocal count
            count += 1
            return items[rng.randrange(len(items))]
        algorithm = UnscoredAffineGuide(n, D, guide)
        rng = SelectOuterBranch(seed, True, algorithm.eta.denominator)
        word = sample_unscored_affine(n, D, guide, rng)
        assert word in items and not rng.first and count > algorithm.B
        actual.append(count)
    return scripted, actual


def missing_ordinary_atom():
    from unscored_affine_guides import UnscoredAffineGuide, sample_unscored_affine

    items = (0, 1, 2)
    observed = set()
    for seed in range(24):
        guide = GuideTape(items)
        algorithm = UnscoredAffineGuide(2, 1, guide)
        rng = SelectOuterBranch(seed, False, algorithm.eta.denominator)
        result = sample_unscored_affine(2, 1, guide, rng)
        assert result == reduce(xor, guide.samples) and 3 not in guide.samples
        observed.add(result)
    assert observed == {0, 1, 2, 3}
    return len(observed)


def main():
    draws, calls = ordinary_draws()
    missing = missing_ordinary_atom()
    scripted, actual = rare_draws()
    print(f"{draws} translated ordinary draws with {calls} sample-only guide calls")
    print(f"Three-point guide produced all {missing} hull points, including its missing atom")
    print(f"Three feasible rare tapes used {scripted} reports; two seeded rare draws used {actual}")


if __name__ == "__main__":
    main()
