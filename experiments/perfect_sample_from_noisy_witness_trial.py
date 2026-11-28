"""Exact uniform generation from a bounded-error simulation of a uniform witness trial."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import comb
from random import Random, SystemRandom


@dataclass(frozen=True)
class Query:
    value: object


@dataclass(frozen=True)
class Finish:
    # Witnesses use the integers encoding all words of the supplied fixed length.
    witness: int | None = None


def majority_probability(probability, copies):
    """Return the exact probability of a strict majority of independent yes answers."""
    p = Fraction(probability)
    if not 0 <= p <= 1 or p.denominator & (p.denominator-1):
        raise ValueError("base query probabilities must be dyadic probabilities")
    if copies <= 0 or copies % 2 == 0:
        raise ValueError("use a positive odd number of decision copies")
    if p == 0 or p == 1:
        return p
    yes, no = p.numerator, p.denominator-p.numerator
    numerator = sum(comb(copies, j)*yes**j*no**(copies-j) for j in range(copies//2+1, copies+1))
    return Fraction(numerator, p.denominator**copies)


class PerfectWitnessSampler:
    """Draw uniformly from a nonempty fiber of a polynomial-time verifier.

    trial(tape, answers) deterministically returns a Query or Finish, where
    tape is an integer encoding tape_bits fair bits and answers is a tuple of
    Booleans. The caller supplies time-bounded trial and verifier functions.
    With the correct oracle, one trial must be exactly uniform on valid
    returns and succeed with probability at least success_lower.

    noisy_answer(query, rng) draws an independent answer with error at most
    one third; exact_probability(query) gives that same callback's dyadic
    affirmative probability. They must describe the *same* decision family.
    A measured Hadamard/Toffoli decision circuit fits this interface.

    The caller bounds the enumeration work at inverse accuracy 2^b by
    2^base_work_exponent times a polynomial in the input size and b, with
    base_work_exponent itself polynomial in the input size. This counts the
    unamplified base solver, trial tree, verifier scan, and table access.
    """

    def __init__(self, *, tape_bits, query_limit, witness_bits, success_lower,
                 base_work_exponent, trial, verifier, noisy_answer, exact_probability):
        sizes = (tape_bits, query_limit, witness_bits, base_work_exponent)
        if any(not isinstance(value, int) or value < 0 for value in sizes):
            raise ValueError("clocks, encoding lengths and work exponent must be nonnegative integers")
        lower = Fraction(success_lower)
        if not 0 < lower <= 1:
            raise ValueError("success_lower must be in (0,1]")
        self.tape_bits = tape_bits
        self.query_limit = query_limit
        self.witness_bits = witness_bits
        self.rare_bits = base_work_exponent+1
        self.trial = trial
        self.verifier = verifier
        self.noisy_answer = noisy_answer
        self.exact_probability = exact_probability

        # Hoeffding gives per-query error <= exp(-k/18) <= 2^(-k/18).
        # Budget at most lower*2^(-rare_bits-witness_bits)/8 for the trial.
        ratio = 8*max(query_limit, 1)/lower
        ceil_ratio = -(-ratio.numerator//ratio.denominator)
        extra = (ceil_ratio-1).bit_length()
        self.copies = 18*(self.rare_bits + witness_bits + extra)+1 if query_limit else 1

    def _step(self, tape, prefix):
        node = self.trial(tape, prefix)
        if isinstance(node, Query):
            return node if len(prefix) < self.query_limit else Finish()
        if not isinstance(node, Finish):
            raise TypeError("the trial must return Query or Finish")
        y = node.witness
        if isinstance(y, int) and 0 <= y < (1 << self.witness_bits) and self.verifier(y):
            return node
        return Finish()

    def _normal(self, rng):
        while True:
            tape = rng.getrandbits(self.tape_bits)
            prefix = ()
            while True:
                node = self._step(tape, prefix)
                if isinstance(node, Finish):
                    if node.witness is not None:
                        return node.witness
                    break
                yes = sum(bool(self.noisy_answer(node.value, rng)) for _ in range(self.copies))
                prefix += (yes > self.copies//2,)

    def residual_weights(self):
        """Exact correction table. All enumeration takes place in this method."""
        masses = defaultdict(Fraction)
        tape_mass = Fraction(1, 1 << self.tape_bits)
        for tape in range(1 << self.tape_bits):
            stack = [((), tape_mass)]
            while stack:
                prefix, path_mass = stack.pop()
                node = self._step(tape, prefix)
                if isinstance(node, Finish):
                    if node.witness is not None:
                        masses[node.witness] += path_mass
                    continue
                yes = majority_probability(self.exact_probability(node.value), self.copies)
                if yes:
                    stack.append((prefix+(True,), path_mass*yes))
                if yes < 1:
                    stack.append((prefix+(False,), path_mass*(1-yes)))
        if not masses:
            raise ValueError("simulated trial has no valid output")
        common = max(probability.denominator for probability in masses.values())
        counts = {y: p.numerator*(common//p.denominator) for y, p in masses.items()}
        total = sum(counts.values())
        witnesses = [y for y in range(1 << self.witness_bits) if self.verifier(y)]
        size = len(witnesses)
        scale = 1 << self.rare_bits
        result = {y: scale*total-(scale-1)*size*counts.get(y, 0) for y in witnesses}
        if min(result.values()) < 0:
            raise ValueError("negative residual; check the trial and decision guarantees")
        return result

    def draw(self, rng=None):
        """Use fresh independent randomness for each draw and each decision call."""
        rng = SystemRandom() if rng is None else rng
        if rng.getrandbits(self.rare_bits):
            return self._normal(rng)
        weights = self.residual_weights()
        ticket = rng.randrange(sum(weights.values()))
        for witness, weight in weights.items():
            if ticket < weight:
                return witness
            ticket -= weight
        raise ArithmeticError("residual weights lost mass")


def finite_control():
    # The ideal two-query trial returns 0, 1 and 2 equally; tape 3 fails.
    # On an incorrect history an invalid three or an over-budget query can
    # also appear, exercising verification and the structural query clock.
    visited = {"noisy": 0, "exact": 0}

    def trial(tape, answers):
        if not answers:
            return Query(("has_rank", tape))
        if len(answers) == 1:
            return Query(("confirm" if answers[0] else "reject", tape))
        if answers == (False, True) and tape == 3:
            return Query(("out_of_budget", tape))
        if answers == (True, True):
            return Finish(tape)
        return Finish()

    def base_probability(query):
        kind, tape = query
        if kind == "reject" or (kind == "has_rank" and tape == 3):
            return Fraction(1, 4)
        if kind != "confirm" and kind != "has_rank":
            raise AssertionError("a clocked out query was evaluated")
        return (Fraction(1), Fraction(3, 4), Fraction(7, 8), Fraction(1))[tape]

    def noisy_answer(query, rng):
        visited["noisy"] += 1
        p = base_probability(query)
        return rng.randrange(p.denominator) < p.numerator

    def exact_probability(query):
        visited["exact"] += 1
        return base_probability(query)

    sampler = PerfectWitnessSampler(
        tape_bits=2, query_limit=2, witness_bits=2, success_lower=Fraction(3, 4),
        base_work_exponent=18, trial=trial, verifier=lambda y: y < 3,
        noisy_answer=noisy_answer, exact_probability=exact_probability)

    class ForceRoute(Random):
        def __init__(self, value, seed):
            super().__init__(seed)
            self.first = value

        def getrandbits(self, n):
            if self.first is not None:
                assert n == sampler.rare_bits
                value, self.first = self.first, None
                return value
            return super().getrandbits(n)

    assert sampler.draw(ForceRoute(1, 47)) in range(3)
    assert visited["noisy"] > 0 and visited["exact"] == 0
    calls = visited["noisy"]
    assert sampler.draw(ForceRoute(0, 51)) in range(3)
    assert visited["noisy"] == calls and visited["exact"] > 0
    residual = sampler.residual_weights()
    # Here the amplified row-to-word probabilities have an independent formula,
    # since a valid ticket requires both of its two queried answers to be yes.
    k = sampler.copies
    once = [majority_probability(base_probability(("has_rank", y)), k)
            *majority_probability(base_probability(("confirm", y)), k)/4 for y in range(3)]
    delta = Fraction(1, 1 << sampler.rare_bits)
    assert set(residual) == set(range(3)) and len(set(residual.values())) == 3
    denominator = max(p.denominator for p in once)
    total_count = sum(int(p*denominator) for p in once)
    assert sum(residual.values()) == len(once)*total_count
    for y, p in enumerate(once):
        h = p/sum(once)
        corrected = (1-delta)*h + delta*Fraction(residual[y], sum(residual.values()))
        assert corrected == Fraction(1, 3)
    assert sampler._step(3, (False, True)) == Finish()
    assert sampler._step(3, (True, True)) == Finish()
    return len(once), k


if __name__ == "__main__":
    atoms, copies = finite_control()
    print(f"Verified both sampling routes and {atoms} exact corrected masses at {copies}-copy majority. "
          "The normal draw used zero exact-probability calls.")
