"""Compile a ternary linear probe into the only positive SAT seed and decode independent trit replies."""

from fractions import Fraction
from itertools import product
from math import ceil, log

from one_positive_seed_in_the_signed_sat_ring import three_branch_parent


def hash_branches(formula, coefficients):
    n = len(coefficients)
    if n < 1 or any(r not in (0, 1, 2) for r in coefficients):
        raise ValueError("supply a nonempty ternary coefficient vector")
    fresh = max(n, max((abs(v) for row in formula for v in row), default=0))
    rows = list(formula)

    def names(k):
        nonlocal fresh
        fresh += k
        return tuple(range(fresh-k+1, fresh+1))

    def proper(literals):
        pads = names(3-len(literals))
        return [tuple(literals)+tuple(v*s for v, s in zip(pads, signs))
                for signs in product((-1, 1), repeat=len(pads))]

    states = [names(3) for _ in range(n+1)]
    for state in states:
        rows.append(state)
        for a in range(3):
            rows.extend(proper((-state[a], -state[(a+1) % 3])))
    rows.extend(proper((states[0][0],)))
    for i, value in enumerate(coefficients):
        x = i+1
        control = names(3)
        carried = names(3)
        for k, (u, c) in enumerate(zip(control, carried)):
            rows.extend(proper((u if k == value else -u,)))
            rows.extend(proper((-c, x)))
            rows.extend(proper((-c, u)))
            rows.append((-x, -u, c))
        for a, before in enumerate(states[i]):
            rows.append((-before, x, states[i+1][a]))
            for k, c in enumerate(carried):
                rows.append((-before, -c, states[i+1][(a+k) % 3]))
    end_pads = [names(2) for _ in range(3)]
    branches = []
    for target in range(3):
        tail = [(v if k == target else -v, s*a, t*b)
                for k, (v, (a, b)) in enumerate(zip(states[-1], end_pads))
                for s, t in product((-1, 1), repeat=2)]
        # Distinct branch lengths preserve the trit address through anonymous variable renaming.
        for _ in range(target):
            tag = names(3)
            tail.extend([tag]*3)
        branches.append(tuple(rows+tail))
    return tuple(branches)


def seed_probe(formula, coefficients):
    return three_branch_parent(hash_branches(formula, coefficients))


def decode_seed_replies(n, predict, verify, advantage, rng, *, failure=0.1):
    """Return a verified Boolean witness using fresh trit samples at shared-suffix addresses."""
    advantage = Fraction(advantage)
    if not 0 < advantage <= Fraction(2, 3) or not 0 < failure < 1 or n < 1:
        raise ValueError("expected a bounded positive prediction advantage and failure probability")
    gamma2 = (3*advantage/2)**2
    cap = int(4/gamma2)
    trials = ceil(18/float(gamma2**2)*log(6*n*cap/failure))
    prefixes = [()]
    calls = 0
    for length in range(1, n+1):
        survivors = []
        for prefix in prefixes:
            for digit in range(3):
                candidate = prefix+(digit,)
                hits = 0
                for _ in range(trials):
                    suffix = tuple(rng.randrange(3) for _ in range(n-length))
                    a = tuple(rng.randrange(3) for _ in range(length))
                    b = tuple(rng.randrange(3) for _ in range(length))
                    first, second = predict(a+suffix), predict(b+suffix)
                    difference = sum(p*(x-y) for p, x, y in zip(candidate, a, b))
                    hits += (first-second-difference) % 3 == 0
                calls += 2*trials
                # The real character equals 1 at equality and -1/2 otherwise.
                if 3*hits-trials >= trials*gamma2:
                    survivors.append(candidate)
        if len(survivors) > cap:
            return None, calls
        prefixes = survivors
    for candidate in prefixes:
        if 2 not in candidate and verify(candidate):
            return candidate, calls
    return None, calls
