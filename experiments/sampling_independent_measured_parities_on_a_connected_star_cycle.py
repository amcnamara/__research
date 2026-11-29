"""Exact ideal and syndrome-preserving word laws for signed repeated independent marks."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F

from css_regular_recognition import linear_solve
from one_marked_row_comparison_at_every_lifted_pivot import MarkedComparisons, rename_marks
from readout_frontier import basis_insert
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def wrong_erased_bit(contrast_squared, rng):
    """Draw a bit with probability (1-sqrt(1-contrast_squared))/2 by dyadic comparisons."""
    def below_cut(u):
        return 2*u < 1 and (1-2*u)**2 > 1-contrast_squared
    if not contrast_squared:
        return False
    numer = 0
    denom = 1
    while True:
        numer = 2*numer + rng.getrandbits(1)
        denom *= 2
        if below_cut(F(numer+1,denom)):
            return True
        if not below_cut(F(numer,denom)):
            return False


@dataclass(frozen=True)
class MarkedWord:
    word: dict
    cost: int
    marked_errors: int
    unprotected: int


class IndependentMarkedGroups:
    def __init__(self, checks):
        self.checks = checks
        votes = defaultdict(Counter)
        for a,b in checks.ordered:
            votes[a][b] += 1
        basis = {}
        if not all(basis_insert(basis,a) for a in votes):
            raise ValueError("distinct received mark directions must be independent")
        self.votes = dict(votes)
        self.preferred = {a:int(c[1]>c[0]) for a,c in votes.items()}

    def draw_values(self, t, rng, *, mode):
        t = F(t)
        if not 0 < t < 1 or mode not in ("ideal","erased"):
            raise ValueError("expected 0 < t < 1 and an ideal or erased draw")
        ratio = (1-t)/(1+t)
        signed_label_mean = (1-t*t)/(1+t*t)
        values = {}
        for a,c in self.votes.items():
            if mode=="ideal":
                odds = ratio**(2*abs(c[0]-c[1]))
                wrong = rng.randrange(odds.denominator+odds.numerator) < odds.numerator
            else:
                wrong = wrong_erased_bit(signed_label_mean**(2*sum(c.values())),rng)
            values[a] = self.preferred[a] ^ wrong
        return values

    def uniform_exterior(self, values, rng):
        n = len(self.checks.sampler.names)
        x = rng.getrandbits(n)
        correction = linear_solve((a,v^((a&x).bit_count()%2)) for a,v in values.items())
        if correction is None:
            raise ArithmeticError("independent mark evaluation was infeasible")
        return x ^ correction

    def protect_received_stars(self, values):
        """Keep the proposed mark values and impose all row requests at copies agreeing with the majority."""
        checks = self.checks
        if set(values) != set(self.votes):
            raise ValueError("supply one bit per measured direction")
        equations = list(values.items())
        unprotected = 0
        marked = 0
        for (a,b), (left,right) in zip(checks.ordered, checks.sampler.stars):
            marked += values[a] != b
            if values[a] != self.preferred[a] or b != self.preferred[a]:
                unprotected += 1
            else:
                start,offset = left[0]
                equations.extend((start^q, offset^c) for side in (left,right) for q,c in side)
        x = linear_solve(equations)
        if x is None:
            return None
        answer = checks.sampler.score(x)
        expected = {pivot: values[a]^b for pivot,(a,b) in checks.probes.items()}
        if checks.profile(answer.word) != expected:
            raise ArithmeticError("the exterior completion changed a measured comparison")
        return MarkedWord(answer.word,answer.errors,marked,unprotected)


def native_repetition_draw(printed, marks, t, rng, *, mode, condition=False):
    printed = tuple(printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    inv = {abs(v):i for i,v in mapping.items()}
    labels = rename_marks(marks,inv)
    checks = MarkedComparisons(rows,labels,set(labels))
    model = IndependentMarkedGroups(checks)
    values = model.draw_values(t,rng,mode=mode)
    if condition:
        answer = model.protect_received_stars(values)
    else:
        x = model.uniform_exterior(values,rng)
        candidate = checks.sampler.score(x)
        count = sum(checks.profile(candidate.word).values())
        answer = MarkedWord(candidate.word,candidate.errors,count,0)
    if answer is None:
        return None
    word = _physical_word(printed,rows,decorated,mapping,answer.word,answer.cost)
    return MarkedWord(word,answer.cost,answer.marked_errors,answer.unprotected)
