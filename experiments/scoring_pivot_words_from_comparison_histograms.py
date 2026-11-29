"""Price signed 15+15 pivot stars and score both exterior orientations."""

from dataclasses import dataclass

from exterior_pair_waves_before_pivot_repair import role_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def comparison_count(i, j):
    return i * j + (15 - i) * (15 - j)


def maximizing_banks():
    banks = {}
    for i in range(16):
        for j in range(i, 16):
            count = comparison_count(i, j)
            if count not in banks or i > banks[count][0]:
                banks[count] = (i, j)
    return banks


BANKS = maximizing_banks()


def histogram_bound(counts, corruptions=0):
    """Sharp integer loss bound if at most this many reported bins are wrong."""
    counts = tuple(counts)
    if type(corruptions) is not int or not 0 <= corruptions <= len(counts):
        raise ValueError("the corruption budget must fit the list of counts")
    if any(type(c) is not int or not 0 <= c <= 225 for c in counts):
        raise ValueError("a reported count must be an integer from zero to 225")
    prices = sorted(BANKS[c][0] for c in counts if c in BANKS)
    forced = len(counts) - len(prices)
    if forced > corruptions:
        raise ValueError("the unattainable bins exceed the corruption budget")
    return (sum(prices[corruptions - forced:]) + 15 * corruptions) // 2


@dataclass
class ScoredHistogram:
    word: dict
    loss: int
    counts: dict
    upper_loss: int


def score_histogram(rows, exterior):
    """Read the given exterior on proper registered stars with sixty distinct ports."""
    rows = tuple(tuple(row) for row in rows)
    names = {abs(lit) for row in rows for lit in row}
    if not exterior.keys() <= names or any(bit not in (0, 1) for bit in exterior.values()):
        raise ValueError("supply Boolean bits on the received exterior names")
    groups = role_rows(rows, names - exterior.keys())
    ordered = [row for group in groups.values() for row in group]
    counts = {}
    for pivot, star in groups.items():
        banks = [0, 0]
        for pivot_lit, first_lit, second_lit in star:
            first = exterior[abs(first_lit)] ^ (first_lit < 0)
            second = exterior[abs(second_lit)] ^ (second_lit < 0)
            banks[pivot_lit < 0] += first == second
        counts[pivot] = comparison_count(*banks)
    flipped = {v: 1 - bit for v, bit in exterior.items()}
    choices = (optimal_word(ordered, exterior), optimal_word(ordered, flipped))
    word = min(choices, key=lambda choice: loss(ordered, choice))
    score = loss(ordered, word)
    upper = histogram_bound(counts.values())
    if score > upper:
        raise ArithmeticError("the comparison count certificate disagrees with the literal score")
    return ScoredHistogram(word, score, counts, upper)


def printed_histogram_word(printed, exterior):
    """Return a complete word on the received signed and permuted native sites."""
    printed = tuple(tuple(row) for row in printed)
    source, decorated, mapping = recover_printed_junctions(printed, source_hints=exterior)
    raw_sites = {abs(lit) for row in source for lit in row}
    bits = {v: exterior[abs(mapping[v])] ^ (mapping[v] < 0)
            for v in raw_sites if abs(mapping[v]) in exterior}
    if len(bits) != len(exterior):
        raise ValueError("unknown physical exterior name")
    raw = score_histogram(source, bits)
    word = _physical_word(printed, source, decorated, mapping, raw.word, raw.loss)
    counts = {abs(mapping[v]): c for v, c in raw.counts.items()}
    return ScoredHistogram(word, raw.loss, counts, raw.upper_loss)

