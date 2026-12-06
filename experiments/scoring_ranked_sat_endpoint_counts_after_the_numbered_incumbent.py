"""Run the published numbered incumbents before a structural or complete weighted SAT read."""

from dataclasses import dataclass
from functools import partial

from charged_quartet_cuts_on_expanding_sat_sources import closest_source_word, majority_word
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from reading_exclusive_domains_on_the_complete_folded_sat_display import fits_one_domain
from reading_folded_sat_domains_after_support_erasing_trims import retained_primary_word
from reading_old_sat_counts_directly_on_three_index_layers import indexed_count_primary
from reading_six_placements_of_signed_sat_endpoint_records import read_six_placements
from reading_signed_sat_occurrences_from_one_ranked_cut import ranked_count_primary
from reading_three_index_sat_endpoint_charts_from_numbered_clauses import read_three_index_chart
from reading_union_labels_on_punctured_folded_sat_scopes import first_constant_pivot


@dataclass
class CountDecision:
    native: PackedNative
    method: str
    prior: tuple
    chosen: tuple
    indexed: object = None


def measured_count_file(filename, repetitions, *, alphabet=None, old_word=majority_word, compare_retained=True,
                        count_layers=3, matched_populations=False):
    if type(repetitions) is not int or repetitions < 4:
        raise ValueError("expected a registered repetition of at least four")
    if count_layers not in (2,3) or count_layers == 2 and alphabet != 60 or matched_populations and count_layers != 2:
        raise ValueError("the single-pair file reader requires the registered 60-index chart")
    native = PackedNative(filename)
    source = native.raw
    constant = first_constant_pivot(source)
    if constant is not None:
        bit,exterior = constant
        choice = native.word(exterior,0,fixed_pivots={s.pivot:bit for s in source.stars})
        return CountDecision(native,"constant pivot",choice,choice)
    names = {abs(v) for _,a,b in source.rows for v in (a,b)}
    def score(exterior):
        return native.word(exterior,0)
    prior = closest_source_word(source,names,old_word,score,read_primary=retained_primary_word if compare_retained else None)
    best = CountDecision(native,"numbered incumbent" if compare_retained else "exterior shortcut",prior,prior)
    if not prior[1]:
        return best
    if repetitions == 4 and (alphabet == 60 or (compare_retained and alphabet == 61)):
        if alphabet == 60:
            observe = partial(read_six_placements,count_layers=count_layers,matched_populations=matched_populations)
            method = "raw two-placement counts" if count_layers == 2 else "raw six-placement counts"
            if matched_populations:
                method = "matched endpoint populations"
        else:
            observe = read_three_index_chart
            method = "three-index endpoint counts"
        try:
            indexed = observe(native,alphabet=alphabet)
            label = indexed.projected.selected
            exterior = indexed.exterior(label)
        except ValueError:
            pass
        else:
            fixed = indexed.pivots(label)
            candidate = min((native.word(exterior,flip,fixed_pivots=fixed) for flip in (0,1)),
                            key=lambda pair:pair[1])
            if candidate[1] < prior[1]:
                best = CountDecision(native,method,prior,candidate,indexed)
    if best.chosen[1] and fits_one_domain(3*len(native.rows),repetitions):
        primary = indexed_count_primary if alphabet == 60 or not compare_retained else ranked_count_primary
        reader = partial(primary,repetitions=repetitions)
        if count_layers == 2:
            reader = partial(reader,layers=2)
        candidate = closest_source_word(source,names,old_word,score,read_primary=reader)
        if candidate[1] < best.chosen[1]:
            best = CountDecision(native,"complete endpoint counts",prior,candidate)
    return best
