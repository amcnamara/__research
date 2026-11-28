"""Finite exact controls for simulating an NP-oracle witness draw and repairing its law."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, prod


def spin_weights():
    """A positive three-site binary ring with a field at its first site."""
    weights = []
    for code in range(8):
        bits = [(code >> i) & 1 for i in range(3)]
        bonds = prod(1 + (bits[i] != bits[(i+1) % 3]) for i in range(3))
        weights.append((1+bits[0])*bonds)
    return weights


def circuit_probability(truth, echo):
    """Enumerate signed Hadamard paths, then a Toffoli error on the answer qubit."""
    state = {int(truth): 1}
    # Bits 1 and 2 are controls, bit zero is the readout. The optional second
    # H on bit one interferes destructively on all paths with that control set.
    gates = (1, 2, 1) if echo else (1, 2)
    for bit in gates:
        mask = 1 << bit
        after = Counter()
        for word, amplitude in state.items():
            after[word & ~mask] += amplitude
            after[word | mask] += -amplitude if word & mask else amplitude
        state = after
    total = 1 << len(gates)
    assert sum(a*a for a in state.values()) == total
    numerator = sum(a*a for word, a in state.items() if (word ^ int((word & 6) == 6)) & 1)
    return Fraction(numerator, total)


def majority(p, copies):
    assert copies % 2 == 1
    return sum(comb(copies, i)*p**i*(1-p)**(copies-i) for i in range(copies//2+1, copies+1))


def quadratic_check():
    """An irrational H-T-H error probability and its exact rare residual."""
    # H T H on |0> gives error |1-exp(i*pi/4)|^2 / 4 = (2-sqrt(2))/4.
    # Represent a+b*sqrt(2) by its two integer coefficients. Keep the common
    # denominator 4^k separate from the two binomial convolution tables.
    bad, good = (2, -1), (2, 1)

    def mul(x, y):
        a, b = x
        c, d = y
        return a*c+2*b*d, a*d+b*c

    def positive(x):
        a, b = x
        if a >= 0 and b >= 0:
            return bool(a or b)
        if a <= 0 and b <= 0:
            return False
        return a*a > 2*b*b if a > 0 else 2*b*b > a*a

    cases = 0
    for k in (1, 7, 15):
        masses = [(1, 0)]
        for _ in range(k):
            updated = [(0, 0)]*(len(masses)+1)
            for i, mass in enumerate(masses):
                for j, p in ((i, good), (i+1, bad)):
                    a, b = mul(mass, p)
                    x, y = updated[j]
                    updated[j] = (a+x, b+y)
            masses = updated
        scale = 4**k
        assert tuple(map(sum, zip(*masses))) == (scale, 0)
        a, b = map(sum, zip(*masses[k//2+1:]))
        assert b and positive((a, b))
        # If this error flips only a uniform one to zero, then the common
        # branch masses are (1+error)/2 and (1-error)/2. Use delta = 1/32.
        residual = [(scale-31*a, -31*b), (scale+31*a, 31*b)]
        assert all(map(positive, residual)) == (k >= 7)
        for sign, (u, v) in zip((1, -1), residual):
            assert 31*(scale+sign*a)+u == 32*scale
            assert 31*sign*b+v == 0
            cases += 1
    return cases


def tape_check():
    # Each answer changes which second query the generator will ask. Enumerate
    # all six noisy answers' native two-bit tapes; compare with the compressed
    # exact transcript calculation using only unamplified response frequencies.
    tickets = range(4)
    counts = Counter()
    for tape in product(tickets, repeat=6):
        first = sum(t != 0 for t in tape[:3]) >= 2
        second = sum((t != 0 if first else t == 0) for t in tape[3:]) >= 2
        counts[first, second] += 1
    p = majority(Fraction(3, 4), 3)
    for a, b in product(range(2), repeat=2):
        child = p if a else 1-p
        assert Fraction(counts[a, b], 4**6) == (p if a else 1-p)*(child if b else 1-child)
    return 4**6


def bounded_trial(witnesses, mode, copies):
    """Rank selection on a small witness fiber, including adaptive prefix search.

    For a chosen rank i, the predicate is 'there exist i+1 distinct witnesses
    at or below this key'. An ideal oracle returns every witness at the same
    probability. The outer random rank and all possible oracle responses are
    enumerated here. Oracle amplification never expands the outer transcript.
    """
    size = 1 << max(witnesses).bit_length()
    valid = set(witnesses)
    cumulative = [sum(w <= cutoff for w in witnesses) for cutoff in range(size)]

    @cache
    def response(truth, echo):
        if mode == "ideal":
            return Fraction(truth)
        if mode == "classical":
            # One-sided control. The toy solver uses just three fair bits.
            hits = sum(truth and tape >= 1 + echo for tape in range(8))
            return majority(Fraction(hits, 8), copies)
        return majority(circuit_probability(truth, echo), copies)

    def answer(rank, cutoff):
        truth = cumulative[cutoff] > rank
        echo = (rank+cutoff) % 3 == 0
        return response(truth, echo)

    masses = Counter()
    visited = 0
    for rank in range(size):
        passes = answer(rank, size-1)
        masses[None] += (1-passes)/size
        stack = [(0, size-1, passes/size)]
        while stack:
            lo, hi, mass = stack.pop()
            if not mass:
                continue
            if lo == hi:
                # A spurious oracle answer can point to a failed witness.
                masses[lo if lo in valid else None] += mass
                visited += 1
                continue
            middle = (lo+hi)//2
            yes = answer(rank, middle)
            stack.append((lo, middle, mass*yes))
            stack.append((middle+1, hi, mass*(1-yes)))
    assert sum(masses.values()) == 1
    return masses, visited


def correction(weights, mode):
    width = (max(weights)-1).bit_length()
    witnesses = tuple((word << width) | j for word, w in enumerate(weights) for j in range(w))
    target = Fraction(1, len(witnesses))
    ideal, _ = bounded_trial(witnesses, "ideal", 1)
    assert len({ideal[w] for w in witnesses}) == 1
    assert ideal[None] < Fraction(4, 5)
    copies, trials, delta = 99, 16, Fraction(1, 64)
    once, leaves = bounded_trial(witnesses, mode, copies)
    fail = once[None]
    multiplier = sum(fail**j for j in range(trials))
    assert multiplier*(1-fail) == 1-fail**trials
    corrected = Counter()
    residual = {}
    for w in witnesses:
        q = once[w]*multiplier + int(w == witnesses[0])*fail**trials
        residual[w] = (target - (1-delta)*q)/delta
        assert residual[w] > 0
        corrected[w >> width] += (1-delta)*q + delta*residual[w]
    assert sum(residual.values()) == 1 and len(set(residual.values())) > 1
    assert corrected == {i: Fraction(weight, sum(weights)) for i, weight in enumerate(weights)}
    # The same exceptional clock can fail to cover an insufficiently accurate
    # common branch. This controls both the sign and the size of the correction.
    coarse, _ = bounded_trial(witnesses, mode, 1)
    f = coarse[None]
    geometric = sum(f**j for j in range(trials))
    assert max(coarse[w]*geometric + int(w == witnesses[0])*f**trials for w in witnesses) > target/(1-delta)
    return len(witnesses), leaves, len(corrected)


if __name__ == "__main__":
    for t in (False, True):
        assert circuit_probability(t, True) == int(t)
        assert circuit_probability(t, False) == (1+2*int(t))*Fraction(1, 4)
    weights = spin_weights()
    totals = [correction(weights, mode) for mode in ("classical", "quantum")]
    expanded, leaves, projected = map(sum, zip(*totals))
    print(f"{tape_check():,} exhaustive amplified adaptive two-query tapes, four signed Hadamard/Toffoli "
          f"controls, {quadratic_check()} exact irrational residual identities, {leaves:,} positive rank-search transcript leaves.")
    print(f"{expanded} exact residual probabilities and {projected} weighted ring projections "
          "across one-sided and coherent oracle controls; both coarse repairs would have a negative mass.")
