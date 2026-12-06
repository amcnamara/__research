"""Keep the largest autarky of a physical component word and price the surviving CNF."""

from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from itertools import product

from indexed_sat_prices_on_two_variable_separators import two_separator_word
from maxsat_words_at_bounded_indexed_matching_deficiency import truth
from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource
from positive_prices_at_six_use_sat_conflict_roots import price_chart, repair_old


def maximum_service_assignment(chart):
    """In each disjoint chart choose the largest number of active terms at zero side loss."""
    word = {}
    for root, cells, side in chart.components:
        labels = [chart.labels[i][root] for i in cells]
        axes = sorted({abs(lit) for row in (labels, *side) for lit in row})
        best_count = -1
        best = None
        for bits in product((0, 1), repeat=len(axes)):
            local = dict(zip(axes, bits, strict=True))
            if any(not any(truth(lit, local) for lit in row) for row in side):
                continue
            active = sum(truth(lit, local) for lit in labels)
            if active > best_count:
                best_count, best = active, local
        if best is None or not word.keys().isdisjoint(axes):
            raise ArithmeticError("infeasible or overlapping local service coordinates")
        word.update(best)
    return word


def contained_autarky(clauses, candidate):
    """Remove touched variables from each unsupported clause, retaining every indexed copy."""
    rows = tuple(tuple(row) for row in clauses)
    held = dict(candidate)
    support = []
    true_rows = defaultdict(list)
    for i, row in enumerate(rows):
        witnesses = {abs(lit) for lit in row if abs(lit) in held and truth(lit, held)}
        support.append(len(witnesses))
        for v in witnesses:
            true_rows[v].append(i)
    queue = deque(i for i, count in enumerate(support) if count == 0)
    while queue:
        for lit in rows[queue.popleft()]:
            v = abs(lit)
            if v in held:
                del held[v]
                for i in true_rows[v]:
                    support[i] -= 1
                    if not support[i]:
                        queue.append(i)
    remaining = tuple(row for row, witnesses in zip(rows, support, strict=True) if not witnesses)
    if any(abs(lit) in held for row in remaining for lit in row):
        raise ArithmeticError("an unsatisfied residual row still meets the proposed autarky")
    return held, remaining


@dataclass(frozen=True)
class ServiceTrace:
    axes: int
    held: int
    initial_loss: int
    remaining_rows: int
    remaining_axes: int
    local_deficiency: int
    emitted_copies: int


def service_autarky_old_word(counts, *, log_multiplier=1, trace=None):
    if type(log_multiplier) is not int or log_multiplier < 0:
        raise ValueError("the deficit multiplier must be a nonnegative integer")
    source = ConflictTreeSource(counts)
    chart = price_chart(source)
    candidate = maximum_service_assignment(chart)
    rows = chart.primary+chart.side
    held, remaining = contained_autarky(rows, candidate)
    prices = []
    cap = log_multiplier*((len(chart.primary)+1).bit_length()-1)
    model, optimum = two_separator_word(remaining, limit=cap, prices=prices if trace is not None else None)
    old, loss = repair_old(source, chart, candidate | model | held)
    if loss != optimum:
        raise ArithmeticError("the recovered old assignment disagrees with its residual optimum")
    if trace is not None:
        trace.append(ServiceTrace(len(candidate), len(held), sum(not any(truth(lit, candidate) for lit in row)
                                                                 for row in rows), len(remaining),
                                  len({abs(lit) for row in remaining for lit in row}),
                                  max((max(p.deficits) for p in prices), default=0), sum(p.copies for p in prices)))
    return old


def service_autarky_center(rows):
    from charged_quartet_cuts_on_expanding_sat_sources import majority_word

    rows = tuple(map(tuple, rows))
    try:
        return service_autarky_old_word(Counter(rows))
    except ValueError:
        return majority_word(rows)


def numbered_service_autarky_word(printed, repetitions):
    from merging_differently_trimmed_queries_on_twin_sat_sites import twin_numbered_word

    return twin_numbered_word(printed, repetitions, service_autarky_center)
