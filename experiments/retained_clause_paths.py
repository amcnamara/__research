"""Exact adaptive path-pair simulation for signed proper ternary measurements."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, prod


SIZE = 16
ZERO = (Q(0), Q(0))

# Different second measurements, and an extra third measurement on one history.
SCHEDULE = {
    (): ((0, 1, 2), 3, Q(3, 4)),
    (0,): ((1, 2, 3), 5, Q(1)),
    (1,): ((0, 1, 3), 6, Q(7, 9)),
    (0, 1): ((0, 2, 3), 2, Q(5, 6)),
}


def local(word, sites):
    return sum(((word >> i) & 1) << j for j, i in enumerate(sites))


def phase_turn(z, quarter_turns):
    a, b = z
    return ((a, b), (-b, a), (-a, -b), (b, -a))[quarter_turns % 4]


def scaled(factor, z):
    return tuple(factor*v for v in z)


def squared(z):
    return z[0]**2+z[1]**2


def initial(kind):
    magnitudes, phases = [], []
    for x in range(SIZE):
        if kind == "uniform":
            magnitude, phase = Q(1, 4), 0
        else:
            # Nonuniform coherent amplitudes with three magnitudes on some local
            # sections, exact zeros, and a quadratic choice of Gaussian-unit phase.
            bits = [x & 1, (x >> 1) & 1, (x >> 3) & 1]
            magnitude = prod(Q(4 if b else 3, 5) for b in bits)
            if ((x >> 2) ^ (x >> 3)) & 1:
                magnitude = Q(0)
            phase = (x.bit_count()+2*int((x & 3) == 3)) % 4
        magnitudes.append(magnitude)
        phases.append(phase)
    assert sum(x*x for x in magnitudes) == 1
    return magnitudes, phases


def monomial(history, outcome, x, phased):
    # A reversible affine permutation, followed by a conditional fourth-root phase.
    control = (len(history)+outcome) % 4
    target = (control+1) % 4
    y = x ^ (((x >> control) & 1) << target)
    if outcome:
        y ^= 1 << ((control+2) % 4)
    phase = (int(bool(x & 2)) + 2*int((x & 5) == 5) + outcome*int(bool(y & 8))) % 4
    return y, phase if phased else 0


@lru_cache(None)
def detector(history):
    sites, f, t = SCHEDULE[history]
    signs = tuple((1+t)**(3-h)*(t-1)**h for h in ((y ^ f).bit_count() for y in range(8)))
    norm = sum(v*v for v in signs)
    assert norm == (2*(1+t*t))**3
    return sites, signs, norm


def direct(initial_vec, phased):
    """Apply each physical failing rank-one detector by a dot product in its block."""
    states = {}

    def visit(history, vec):
        if history not in SCHEDULE:
            states[history] = [squared(z) for z in vec]
            return
        sites, direction, norm = detector(history)
        support = sum(1 << i for i in sites)
        failing = [ZERO]*SIZE
        for base in range(SIZE):
            if base & support:
                continue
            indices = [x for x in range(SIZE) if (x & ~support) == base]
            overlap = tuple(sum(direction[local(x, sites)]*vec[x][k] for x in indices)
                            for k in range(2))
            for x in indices:
                failing[x] = scaled(direction[local(x, sites)]/norm, overlap)
        passing = [(a-c, b-d) for (a, b), (c, d) in zip(vec, failing)]
        for b, branch in enumerate((passing, failing)):
            after = [ZERO]*SIZE
            for x, z in enumerate(branch):
                y, k = monomial(history, b, x, phased)
                after[y] = phase_turn(z, k)
            visit(history+(b,), after)

    visit((), initial_vec)
    assert sum(sum(v) for v in states.values()) == 1
    return states


def gamma(history):
    return 1+16*(1-SCHEDULE[history][2]**3)


@lru_cache(None)
def edges(history, phased):
    """Store abs(K_b)/gamma in both directions, with its amplitude phase."""
    sites, v, norm = detector(history)
    support = sum(1 << i for i in sites)
    forward = [[] for _ in range(SIZE)]
    reverse = [[[] for _ in range(SIZE)] for _ in range(2)]
    for x in range(SIZE):
        for z in range(SIZE):
            if (x ^ z) & ~support:
                continue
            f = v[local(z, sites)]*v[local(x, sites)]/norm
            for b, entry in enumerate((int(x == z)-f, f)):
                if not entry:
                    continue
                y, k = monomial(history, b, z, phased)
                phase = (k+2*int(entry < 0)) % 4
                mass = abs(entry)/gamma(history)
                forward[x].append((b, y, mass, phase))
                reverse[b][y].append((x, mass, phase))
    for choices in forward:
        assert sum(p for _, _, p, _ in choices) <= 1
    for outcome in reverse:
        for choices in outcome:
            assert sum(p for _, p, _ in choices) <= 1
    return forward, reverse


def forward_law(mags, phased):
    complete = defaultdict(Q)
    abort = Q(0)

    def visit(h, x, mass):
        nonlocal abort
        if h not in SCHEDULE:
            complete[h, x] += mass
            return
        choices = edges(h, phased)[0][x]
        abort += mass*(1-sum(p for _, _, p, _ in choices))
        for b, y, p, _ in choices:
            visit(h+(b,), y, mass*p)

    for x, a in enumerate(mags):
        if a:
            visit((), x, a*a)
    assert sum(complete.values())+abort == 1
    return complete, abort


def reverse_buckets(history, y, mags, phases, phased):
    # Paths can be grouped by initial amplitude modulus and their total phase.
    # Within each bucket F_pi/R_pi is the one initial point probability.
    finished, abort = defaultdict(Q), Q(0)

    def visit(h, x, mass, cumulative):
        nonlocal abort
        if not h:
            finished[mags[x], (cumulative+phases[x]) % 4] += mass
            return
        prefix, b = h[:-1], h[-1]
        choices = edges(prefix, phased)[1][b][x]
        abort += mass*(1-sum(p for _, p, _ in choices))
        for previous, p, k in choices:
            visit(prefix, previous, mass*p, (cumulative+k) % 4)

    visit(history, y, Q(1), 0)
    assert sum(finished.values())+abort == 1
    return finished, abort


def rational_root(value):
    root = Q(isqrt(value.numerator), isqrt(value.denominator))
    assert root**2 == value
    return root


def verify(kind, phased):
    mags, phases = initial(kind)
    initial_vec = [phase_turn((a, 0), k) for a, k in zip(mags, phases)]
    quantum = direct(initial_vec, phased)
    forward, f_abort = forward_law(mags, phased)
    abort_mass = f_abort
    mixture_mass = Q(0)
    negative_pairs = invisible_starts = endpoints = 0
    accepted_pair = accepted_direct = Q(0)
    for h, wordlaw in quantum.items():
        price = prod(gamma(h[:j])**2 for j in range(len(h)))
        transcript_pair = Q(0)
        for y, prob in enumerate(wordlaw):
            endpoints += 1
            assert prob <= price*forward[h, y]
            buckets, r_abort = reverse_buckets(h, y, mags, phases, phased)
            assert forward[h, y] == sum(a*a*r for (a, _), r in buckets.items())
            abort_mass += forward[h, y]*r_abort
            total = Q(0)
            for (a, k), r in buckets.items():
                for (b, ell), s in buckets.items():
                    q1, q2 = a*a*r*s, b*b*r*s
                    proposal = (q1+q2)/2
                    mixture_mass += proposal
                    if not proposal:
                        continue
                    root = rational_root(q1*q2)
                    if bool(a) != bool(b):
                        assert root == 0
                        invisible_starts += 1
                    cosine = (1, 0, -1, 0)[(k-ell) % 4]
                    score = price*root/proposal*cosine
                    assert abs(score) <= price
                    negative_pairs += score < 0
                    total += proposal*score
            assert total == prob
            transcript_pair += total
            # Nonlinear, overlapping proper rows, plus an acceptance condition on
            # the first recorded outcome. This scores an actual verified word.
            if h[0] and local(y, (0, 1, 3)) != 1 and local(y, (1, 2, 3)) != 6:
                accepted_pair += total
                accepted_direct += prob
        assert transcript_pair == sum(wordlaw)
    assert mixture_mass+abort_mass == 1
    assert 0 < f_abort < abort_mass < 1
    assert 0 < accepted_pair == accepted_direct < 1
    assert negative_pairs > 0
    assert kind == "uniform" or invisible_starts > 0
    return quantum, endpoints, negative_pairs, invisible_starts


if __name__ == "__main__":
    points = signs = zeros = changed = 0
    for kind in ("uniform", "nonuniform"):
        laws = []
        for phased in (False, True):
            law, n, negatives, invisible = verify(kind, phased)
            laws.append(law)
            points += n
            signs += negatives
            zeros += invisible
        differences = sum(x != y for key in laws[0] for x, y in zip(laws[0][key], laws[1][key]))
        assert differences > 0
        changed += differences
    print(f"Verified {points} joint transcript/word probabilities and pointwise bounds, "
          f"{signs} negative path-pair buckets, and {zeros} zero-support ordered buckets.")
    print(f"Removing monomial phases changed {changed} joint probabilities. "
          "All four complete pair samplers normalized with both abort stages.")
