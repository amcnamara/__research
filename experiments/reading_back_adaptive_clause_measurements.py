"""Exact finite readback, entropy, and raw-clause checks using rational arithmetic."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import lcm, prod


def entropy_power(p):
    """Return 2**(denominator(p)*h2(p)) as an exact rational."""
    n, d = p.numerator, p.denominator
    return F(d**d, n**n * (d - n)**(d - n))


def uniform_entropy_bound(k, D, error):
    return D**error.denominator * entropy_power(error)**k >= 2**(k * error.denominator)


def physical_entropy_bound(active, D, minority, error):
    a, e = minority.denominator, error.denominator
    period = lcm(a, e)
    ratio = entropy_power(minority)**(period // a) / entropy_power(error)**(period // e)
    return D**(period * active.denominator) >= ratio**active.numerator


def pauli_error(axis, eigenbit, query_axis, recorded):
    return F(recorded != eigenbit) if query_axis == axis else F(1, 2)


def alternating_and_stopped():
    for k in range(1, 9):
        error = F(0)
        for b in product((0, 1), repeat=k):
            error += sum(pauli_error((k - 1) % 2, b[-1], j % 2, v) for j, v in enumerate(b))
        error /= k * 2**k
        assert error == F(k - 1, 2 * k) and uniform_entropy_bound(k, 2, error)

    # The initial diagonal state has Pr[Z=1]=1/4. Stop on a leading zero.
    # Surviving histories alternate Z, X, Z, with fresh fair later bits.
    leaves = {(0,): F(3, 4)}
    leaves.update({(1, s, t): F(1, 16) for s, t in product((0, 1), repeat=2)})
    active = sum(prob * len(b) for b, prob in leaves.items())
    errors = sum(prob * sum(pauli_error((len(b) - 1) % 2, b[-1], j % 2, v)
                            for j, v in enumerate(b)) for b, prob in leaves.items())
    assert active == F(3, 2) and errors / active == F(1, 6)
    assert physical_entropy_bound(active, 2, F(1, 4), errors / active)


def commuting_control():
    k = 5
    prefixes = {}
    terminals = set()
    for hidden in product((0, 1), repeat=k):
        sites = list(range(k))
        outcomes = []
        while sites:
            pivot = sites.pop(-1 if outcomes and outcomes[-1] else 0)
            prefixes[tuple(outcomes)] = pivot
            outcomes.append(hidden[pivot])
        terminals.add(tuple(outcomes))
        assert all(hidden[prefixes[tuple(outcomes[:j])]] == v for j, v in enumerate(outcomes))
    assert len(terminals) == 2**k and len(prefixes) == 2**k - 1
    assert uniform_entropy_bound(k, 2**k, F(0))
    assert not uniform_entropy_bound(k, 2**k - 1, F(0))


def overwrite_control():
    n = 5
    scopes = [(0, 1, 2), (1, 2, 3), (2, 3, 4)]
    # Forbid all corners except all-one on each scope. A persistent measurement
    # of the all-one word changes each site at most once.
    @cache
    def time(word):
        failed = [s for s in scopes if any(word[i] == 0 for i in s)]
        if not failed:
            return F(0)
        stay = 0
        gains = F(0)
        for s in failed:
            for i in s:
                if word[i]:
                    stay += 1
                else:
                    changed = tuple(1 if j == i else v for j, v in enumerate(word))
                    gains += time(changed)
        count = 3 * len(failed)
        assert 3 * (count - stay) >= count
        return (count + gains) / (count - stay)

    for w in product((0, 1), repeat=n):
        assert time(w) <= 3 * (n - sum(w))
    return time((0,) * n)


def histogram_control():
    # On three Z sites and three X sites use (A,-A,A), which never yields
    # all-one jointly within its clause. Duplicate both clauses so that the
    # schedule contains two histories for every site.
    scopes = [(0, 1, 2), (3, 4, 5)]
    origins = (0, 0, 0, 1, 1, 1)
    negate = (0, 1, 0, 0, 1, 0)
    schedule = (0, 3, 1, 4, 2, 5) * 2
    failures = passing = 0
    for history in product((0, 1), repeat=len(schedule)):
        counts = [0] * 6
        twice_errors = 0
        for i, physical_bit in zip(schedule, history):
            counts[i] += physical_bit ^ negate[i]
            twice_errors += 1 if origins[i] != 1 else 2 * (physical_bit != history[-1])
        # Each histogram proposes one with probability counts[i]/2.
        raw_mean = F(sum(prod(counts[i] for i in s) for s in scopes), 16)
        readback = F(twice_errors, 2 * len(history))
        assert raw_mean <= 3 * readback
        if raw_mean:
            failures += 1
        # Exact conditional expectation on independent histograms.
        for i in range(6):
            if counts[i] == 1:
                counts[i] = 0  # Setting zero minimizes these monotone corner indicators.
        actual = F(sum(all(counts[i] == 2 for i in s) for s in scopes), 2)
        assert actual <= raw_mean
        passing += actual == 0
    assert 0 < failures < 2**len(schedule)
    return 2**len(schedule), passing


if __name__ == "__main__":
    alternating_and_stopped()
    commuting_control()
    steps = overwrite_control()
    histories, passing = histogram_control()
    print(f"8 alternating-qubit entropy checks; 32 persistent commuting histories; "
          f"stopped error 1/6 at 3/2 active steps; 32 failed-clause starts "
          f"(all-zero expected steps {steps}); {histories} histogram bounds, {passing} zero-loss words")
