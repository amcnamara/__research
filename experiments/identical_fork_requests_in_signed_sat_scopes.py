"""Match distinct signed fork requests and restore the named old and native assignments."""

from collections import Counter
from dataclasses import dataclass

from binary_fork_projection_on_numbered_sat import fork_formula
from binary_low_services_on_numbered_sat import BinaryLowSource
from matched_components_at_the_clause_cutoff import maximum_matching
from separating_mixed_services_on_numbered_sat import numbered_service_pair


def request_matching(clauses):
    choices = {i: tuple(sorted(set(map(abs, row)))) for i, row in enumerate(clauses)}
    return maximum_matching(range(len(clauses)), choices)[0]


@dataclass
class RequestFit:
    word: dict
    empty_requests: int
    deficiency: int
    loss: int


def fitted_requests(rows, pins=None):
    """Count empty occurrences separately. Every other signed request occurs at most twice."""
    source = BinaryLowSource(Counter(rows))
    formula = fork_formula(source, pins)
    weights = Counter(formula.clauses)
    empty = weights.pop((), 0)
    if any(w > 2 for w in weights.values()):
        raise ArithmeticError("a nonempty signed clause consumed more than two copies of a literal")
    distinct = tuple(sorted(weights))
    matched = request_matching(distinct)
    bits = dict.fromkeys(range(1, len(formula.variables) + 1), 0)
    for i, v in matched.items():
        bits[v] = int(v in distinct[i])
    modes = dict(pins or {})
    for i, h in enumerate(formula.variables, 1):
        modes[h] = source.highs[h].maximal[bits[i]]
    word = source.match(modes)
    loss = source.cost(word)
    expected = empty + sum(weight for row, weight in weights.items()
                           if all(bits[abs(v)] == (v < 0) for v in row))
    if loss != expected:
        raise ArithmeticError("projected multiplicities disagree with the attained old clause loss")
    return RequestFit(word, empty, len(distinct)-len(matched), loss)


def distinct_fork_word(rows):
    """Return a certified perfect assignment when the matched request word is perfect."""
    fit = fitted_requests(rows)
    return fit.word if fit.loss == 0 else None


def distinct_or_safe_word(rows):
    fit = fitted_requests(rows)
    if fit.loss == 0:
        return fit.word
    safe = BinaryLowSource(Counter(rows)).fit()
    return fit.word if fit.loss <= safe.failed else safe.word


def numbered_request_pair(printed, repetitions):
    return numbered_service_pair(printed, repetitions, distinct_or_safe_word)
