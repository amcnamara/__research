"""Exact small current laws and closed-current reports at a binary target."""

from collections import Counter, defaultdict
from fractions import Fraction

from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from synthesizing_pauli_clause_updates import parity


def positive_sectors(rows, activity):
    """Enumerate unnormalized positive sector weights, for finite checks."""
    sectors = Counter()
    for word in range(1 << len(rows)):
        sectors[row_sum(rows,word)] += activity**word.bit_count()
    return sectors


def closed_current_law(rows, activity):
    if not 0 < activity < 1:
        raise ValueError("current activity must lie between zero and one")
    weights = {word:activity**word.bit_count() for word in range(1 << len(rows))
               if not row_sum(rows,word)}
    normal = sum(weights.values())
    return {word:w/normal for word,w in weights.items()}


def sign_norm(law, target):
    return sum(prob*(-1)**parity(word&target) for word,prob in law.items())


def adaptive_transcript_distance(law, target, select, depth):
    """Compare the physical sign with an independent fair sign on the same law.

    The next inspected row may depend on the received sign and prior answers.
    The coordinate identities are determined by the same public policy in both laws.
    """
    real = defaultdict(Fraction)
    independent = defaultdict(Fraction)
    for word,probability in law.items():
        sign = parity(word&target)
        for reported in (0,1):
            history = []
            for _ in range(depth):
                i = select(reported,history)
                if i < 0 or any(seen == i for seen,_ in history):
                    raise ValueError("the decision tree must query fresh positions")
                history.append((i,(word>>i)&1))
            key = (reported,tuple(history))
            independent[key] += probability/2
            if sign == reported:
                real[key] += probability
    return sum(abs(real[x]-independent[x]) for x in independent)/2


def even_current_sample(n, activity, rng):
    """Exact conditional binomial sample on a rank-one repetition control."""
    if n < 0 or not 0 < activity < 1:
        raise ValueError("nonnegative length and activity strictly between zero and one are required")
    # Remaining parity sums are proportional to (1+v)^m plus or minus (1-v)^m.
    q = (1-activity)/(1+activity)
    p = activity/(1+activity)
    required = 0
    word = 0
    for i in range(n):
        left = n-i
        chance = p*(1-(-1)**required*q**(left-1))/(1+(-1)**required*q**left)
        value = rng.randrange(chance.denominator) < chance.numerator
        if value:
            word |= 1 << i
            required ^= 1
    if required:
        raise ArithmeticError("the sampled current did not return")
    return word


def rank_one_read(n, target, i, activity):
    """Closed sign normalization and the positive primal spin at an addressed row."""
    if not 0 <= target < 1 << n or not 0 <= i < n:
        raise ValueError("target or queried row outside the print")
    q = (1-activity)/(1+activity)
    d = target.bit_count()
    positive, negative = q**d,q**(n-d)
    return (positive+negative)/(1+q**n),((-1)**((target>>i)&1))*(positive-negative)/(positive+negative)
