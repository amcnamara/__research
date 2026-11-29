"""Draw uniformly from an unknown binary affine hull using only guide samples.

On each parity nonconstant on the hull, both signs must have probability at
least 1/(4D). The guide may miss individual hull points. A typical call
returns a uniform combination of sampled differences. Each undersized span
has its own exact correction. Run the module for the finite controls.
"""

from collections import defaultdict
from fractions import Fraction as F
from math import ceil, gcd
from random import Random, SystemRandom

from partial_native_pins_from_sampler_supports import basis, outside
from passive_packet_perfect_sample import coin
from unscored_affine_guides import UnscoredAffineGuide, reciprocal_coin


def draw_from_learned_set(ops, rng=None):
    """Shared exact control for a nonempty target in a known finite ambient set.

    ops.N is the ambient cardinality. learn(rng) returns an opaque nonempty
    subset of the target. For that subset, escape(flat,rng) has probability
    zero if it equals the target and at least 3/4 otherwise. license(flat,x,rng)
    has probability exactly 1/2 at target points and zero elsewhere. Each
    invocation uses fresh randomness, including on a repeated point. The
    remaining hooks are in_flat(flat,x), flat_size(flat), flat_draw(flat,rng)
    (uniform on the flat), and ambient(rng) (uniform on the whole ambient set).
    """
    rng = SystemRandom() if rng is None else rng
    N = ops.N
    if type(N) is not int or N < 1:
        raise ValueError("expected a positive integer ambient size")
    bits = (N-1).bit_length()
    flat = ops.learn(rng)
    for _ in range(bits+1):
        if ops.escape(flat, rng):
            def missing():
                return not ops.escape(flat, rng)
            if reciprocal_coin(F(1, 2), missing, F(1, 2), rng):
                break
    else:
        return ops.flat_draw(flat, rng)

    # Given a proper flat, its no-trigger mass is epsilon=2**(-bits-1).
    # A licensed ambient y has probability M/(2*N) for unknown target size M.
    size = ops.flat_size(flat)
    while True:
        x = ops.ambient(rng)
        if not ops.license(flat, x, rng):
            continue
        if ops.in_flat(flat, x) and rng.randrange(size) == 0:
            if N == 1 << bits or coin(F(N, 1 << bits), rng):
                if ops.license(flat, ops.ambient(rng), rng):
                    continue
        return x


def uniform_on_span(a, pivots, rng):
    """Uniform coefficient bits on an independent binary basis, translated by a."""
    coefficients = rng.randrange(1 << len(pivots))
    word = a
    for j, row in enumerate(pivots.values()):
        if coefficients >> j & 1:
            word ^= row
    return word


class LearnedAffineHull:
    def __init__(self, n, D, guide):
        self.source = UnscoredAffineGuide(n, D, guide)
        self.N = self.source.N
        self.learning_draws = ceil(4*self.source.D*(3*n+4))
        self.detector_draws = ceil(12*self.source.D)

    def learn(self, rng):
        a = self.source._word(rng)
        return a, basis(self.source._word(rng) ^ a for _ in range(self.learning_draws))

    def escape(self, flat, rng):
        a, pivots = flat
        return any(outside(self.source._word(rng) ^ a, pivots)
                   for _ in range(self.detector_draws))

    def license(self, flat, x, rng):
        a, _ = flat
        return self.source.support_gate(x, rng, a=a)

    def in_flat(self, flat, x):
        a, pivots = flat
        return not outside(x ^ a, pivots)

    def flat_size(self, flat):
        _, pivots = flat
        return 1 << len(pivots)

    def flat_draw(self, flat, rng):
        a, pivots = flat
        return uniform_on_span(a, pivots, rng)

    def ambient(self, rng):
        return rng.randrange(self.N)

    def draw(self, rng=None):
        return draw_from_learned_set(self, rng)


def sample_learned_affine(n, D, guide, rng=None):
    return LearnedAffineHull(n, D, guide).draw(rng)


class LearnedGroupCoset:
    """Uniform on the smallest left coset containing an independent group guide.

    N is the known finite ambient group order. For each a in guide support and
    proper subgroup J of its difference group H, Pr(Y outside aJ) >= 1/(4D).
    A uniform-target reverse-moment bound D suffices. The group supplies
    N, inverse(x), multiply(x,y), generated(iterable), contains(subgroup,x),
    subgroup_size(subgroup), subgroup_draw(subgroup,rng), and ambient(rng).
    Both draw operations must be exactly uniform on their named sets.
    """
    def __init__(self, group, D, guide):
        self.group = group
        self.guide = guide
        self.N = group.N
        D = F(D)
        if type(self.N) is not int or self.N < 1 or D < 1:
            raise ValueError("expected a positive finite group order and D >= 1")
        bits = (self.N-1).bit_length()
        self.learning_draws = ceil(4*D*(12*bits+32))
        self.license_draws = self.learning_draws
        self.detector_draws = ceil(12*D)

    def _generated(self, inverse_origin, draws, rng):
        differences = (self.group.multiply(inverse_origin, self.guide(rng))
                       for _ in range(draws))
        return self.group.generated(differences)

    def learn(self, rng):
        a = self.guide(rng)
        inverse = self.group.inverse(a)
        return a, inverse, self._generated(inverse, self.learning_draws, rng)

    def in_flat(self, flat, x):
        _, inverse, subgroup = flat
        return self.group.contains(subgroup, self.group.multiply(inverse, x))

    def escape(self, flat, rng):
        return any(not self.in_flat(flat, self.guide(rng)) for _ in range(self.detector_draws))

    def license(self, flat, x, rng):
        _, inverse, _ = flat
        difference = self.group.multiply(inverse, x)

        def spanned():
            subgroup = self._generated(inverse, self.license_draws, rng)
            return self.group.contains(subgroup, difference)

        if not spanned():
            return False
        # Each discovery doubles subgroup order. Until completion the discovery
        # chance is >=1/(4D), so the fresh batch spans with probability >15/16.
        return reciprocal_coin(F(1, 2), lambda: not spanned(), F(1, 2), rng)

    def flat_size(self, flat):
        return self.group.subgroup_size(flat[2])

    def flat_draw(self, flat, rng):
        a, _, subgroup = flat
        return self.group.multiply(a, self.group.subgroup_draw(subgroup, rng))

    def ambient(self, rng):
        return self.group.ambient(rng)

    def draw(self, rng=None):
        return draw_from_learned_set(self, rng)


class _ExactTape:
    """A specified positive-probability sequence of randrange outcomes."""
    def __init__(self, choices):
        self.choices = iter(choices)

    def randrange(self, stop):
        bound, value = next(self.choices)
        assert stop == bound and 0 <= value < stop
        return value

    def exhausted(self):
        assert next(self.choices, None) is None


def _flats(n):
    words = range(1 << n)
    level = {frozenset({a}) for a in words}
    all_flats = set(level)
    for _ in range(n):
        level = {flat | frozenset(x ^ delta for x in flat)
                 for flat in level for delta in words if min(flat) ^ delta not in flat}
        all_flats.update(level)
    return all_flats


def _check_flats():
    pairs = atoms = 0
    for n in range(5):
        N = 1 << n
        flats = _flats(n)
        for S in flats:
            a = min(S)
            pivots = basis(x ^ a for x in S)
            emitted = {uniform_on_span(a, pivots, _ExactTape([(len(S), i)]))
                       for i in range(len(S))}
            assert emitted == S
        for H in flats:
            # License is half on each hull point. Sum the independent ambient y
            # explicitly; the executable does this without having H or its size.
            hit_y = sum((F(y in H, 2*N) for y in range(N)), F(0))
            for S in flats:
                if not S <= H:
                    continue
                pairs += 1
                learned = {x: F(x in S, len(S)) for x in range(N)}
                if S == H:
                    output = learned
                else:
                    remain = {x: F(x in H, 2*N)*(1 - (hit_y/len(S) if x in S else 0))
                              for x in range(N)}
                    acceptance = sum(remain.values())
                    epsilon = F(1, 2*N)
                    assert acceptance == F(len(H), 2*N)*(1-epsilon)
                    output = {x: epsilon*learned[x]+(1-epsilon)*remain[x]/acceptance
                              for x in range(N)}
                assert output == {x: F(x in H, len(H)) for x in range(N)}
                atoms += N
    return pairs, atoms


def _check_draws():
    # Every following tape is possible under a guide uniform on {0,1,2}.
    # It misses 3, while its affine hull is the four-point space and D=1 suffices.
    calls = 0
    def guide(rng):
        nonlocal calls
        calls += 1
        return rng.randrange(3)

    sampler = LearnedAffineHull(2, 1, guide)
    learn_point = [(3, 0)]*(1+sampler.learning_draws)
    no_escape = [(3, 0)]*sampler.detector_draws
    trigger = [(3, 1), (2, 0)]
    # Real half-license: all differences spanning the proposal, immediate reciprocal success.
    license_yes = [(3, 1), (3, 2)]+[(3, 0)]*(sampler.source.B-2)+[(2, 0)]
    cases = [
        (learn_point+3*no_escape+[(1, 0)], 0),
        # A learned line emits its second point even when it misses the true plane.
        ([(3, 1), (3, 0)]+[(3, 1)]*(sampler.learning_draws-1)+3*no_escape+[(2, 1)], 0),
        # Reject licensed core proposal 0 by fresh licensed y=2, then emit missing word 3.
        (learn_point+no_escape+trigger+[(4, 0)]+license_yes+[(1, 0), (4, 2)]+license_yes
         +[(4, 3)]+license_yes, 3),
        # A point outside the first sampled difference span fails the first license.
        (learn_point+trigger+[(4, 3)]+[(3, 0)]*sampler.source.B
         +[(4, 3)]+license_yes, 3),
    ]
    for choices, expected in cases:
        tape = _ExactTape(choices)
        assert sampler.draw(tape) == expected
        tape.exhausted()

    rng = Random(180271)
    reports = defaultdict(int)
    for _ in range(128):
        reports[sampler.draw(rng)] += 1
    assert set(reports) == set(range(4))
    # A proper affine plane in a larger cube, with a nonzero affine offset.
    shifted = LearnedAffineHull(5, 1, lambda r: (17, 19, 20)[r.randrange(3)])
    assert {shifted.draw(rng) for _ in range(64)} == {17, 19, 20, 22}
    assert sample_learned_affine(0, 1, lambda _: 0, rng) == 0
    return len(cases), 193, calls


def _check_other_ambient_sizes():
    # In a non-power-of-two ambient set the factor N/2**bits matters on the
    # second licensed draw. Enumerate all nested cardinalities and both types
    # of target atom in the residual.
    comparisons = 0
    for N in (3, 5, 6, 7, 9):
        bits = (N-1).bit_length()
        eps = F(1, 2 << bits)
        for M in range(2, N+1):
            for size in range(1, M):
                for x in range(N):
                    on_flat = x < size
                    short = F(on_flat, size)
                    reject = F(N, 1 << bits)*F(M, 2*N)/size if on_flat else 0
                    long = F(x < M, M)*(1-reject)/(1-eps)
                    assert eps*short+(1-eps)*long == F(x < M, M)
                    comparisons += 1

    class FixedSubset:
        N = 3
        def learn(self, rng): return {0}
        def escape(self, flat, rng): return True
        def license(self, flat, x, rng): return x in (0, 2) and rng.randrange(2) == 0
        def in_flat(self, flat, x): return x in flat
        def flat_size(self, flat): return len(flat)
        def flat_draw(self, flat, rng): return 0
        def ambient(self, rng): return rng.randrange(3)

    common = [(2, 0), (3, 0), (2, 0), (1, 0)]
    for choices, output in ((common+[(4, 3)], 0),
                            (common+[(4, 0), (3, 2), (2, 0), (3, 2), (2, 0)], 2)):
        tape = _ExactTape(choices)
        assert draw_from_learned_set(FixedSubset(), tape) == output
        tape.exhausted()
    return comparisons


def _check_group():
    class CyclicSix:
        N = 6
        def inverse(self, x): return -x % 6
        def multiply(self, x, y): return (x+y) % 6
        def generated(self, differences):
            # A subgroup of Z/6 is its multiples of step. Six denotes the identity subgroup.
            step = 6
            for x in differences:
                step = gcd(step, x)
            return step
        def contains(self, step, x): return x % step == 0
        def subgroup_size(self, step): return 6//step
        def subgroup_draw(self, step, rng): return step*rng.randrange(6//step)
        def ambient(self, rng): return rng.randrange(6)

    sampler = LearnedGroupCoset(CyclicSix(), 1, lambda rng: (1, 3)[rng.randrange(2)])
    assert sampler.learning_draws == sampler.license_draws == 272
    assert sampler.detector_draws == 12
    # After learning only {1}, witness 3 triggers. Fresh differences span 5-1.
    choices = ([(2, 0)]*(1+sampler.learning_draws)+[(2, 1), (2, 0), (6, 5)]
               +[(2, 1)]*sampler.license_draws+[(2, 0)])
    tape = _ExactTape(choices)
    assert sampler.draw(tape) == 5
    tape.exhausted()
    rng = Random(619)
    assert {sampler.draw(rng) for _ in range(48)} == {1, 3, 5}
    return 49


if __name__ == "__main__":
    pairs, atoms = _check_flats()
    paths, draws, calls = _check_draws()
    other = _check_other_ambient_sizes()
    group = _check_group()
    print(f"{pairs} nested affine flat pairs, {atoms} conditional atoms, {paths} exact tapes, "
          f"{draws} seeded draws, {calls} three-point guide calls, {other} nonbinary-size atoms, "
          f"{group} production group draws")
