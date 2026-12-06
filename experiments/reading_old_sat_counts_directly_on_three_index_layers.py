"""Run ranked union, signed multiplicity and word reconstruction directly on indexed SAT sites."""

from fractions import Fraction
from functools import partial

from charged_quartet_cuts_on_expanding_sat_sources import closest_numbered_word, closest_scope_choices, majority_word, signed_bank_weights
from identifying_left_queries_from_opposite_folded_banks import bank_scopes, consistent, selector_relations
from observing_signed_sat_banks_on_disjoint_index_pairs import indexed_bank_views
from reading_exclusive_domains_on_the_complete_folded_sat_display import fits_one_domain
from reading_folded_sat_unions_by_ranked_bank_degrees import complete_rank_parameters, fixed_cut_patterns, ranked_bank_cut
from reading_signed_sat_occurrences_from_one_ranked_cut import fixed_cut_occurrences
from reading_union_labels_on_punctured_folded_sat_scopes import binary_or_retained_numbered_word
from recovering_original_clauses_from_repeated_query_evaluations import recover_original
from removing_copy_indices_from_complete_signed_stars import remove_indices


def indexed_rank_data(laws,repetitions):
    banks,scopes = bank_scopes(laws)
    relations = []
    union,cuts = [],{}
    # Three distinct index colors are retained on each complete right scope.
    for sites,_,_ in scopes:
        if len(sites)%3:
            raise ValueError("the triangle roster does not contain three complete layers")
        complete_rank_parameters(len(sites)//3,repetitions)
    if not scopes:
        raise ValueError("no indexed right scope")
    _,common = selector_relations(laws)
    for (sites,indices,arms),(old_indices,words) in zip(scopes,common,strict=True):
        u,d,q,size,rate = complete_rank_parameters(len(sites)//3,repetitions)
        if old_indices != indices or not words or len(arms) > 3**u*(1 << (1 << u)):
            raise ValueError("the signed index-triangle bank roster is inconsistent")
        removed = frozenset()
        if len(sites) == 3*size:
            labels = set(words)
        else:
            removed = ranked_bank_cut(sites,arms,3*rate).removed
            labels,_ = fixed_cut_patterns(sites,arms,removed,3*size//2,q*d)
        if not words.keys() <= labels:
            raise ValueError("a measured common evaluation is missing from the indexed union")
        relations.append((indices,words))
        union.append(labels)
        cuts[frozenset(sites)] = removed
    return banks,scopes,relations,union,cuts


def extend_indexed_word(views,triangle_banks,scopes,chosen):
    full_arms = {}
    for small,large in views.extended.items():
        for key,body in ((small,large),(small[::-1],large[::-1])):
            if full_arms.setdefault(key,body) != body:
                raise ValueError("the indexed bank orientations have incompatible extensions")
    _,whole = bank_scopes(full_arms.values())
    home = {v:i for i,(sites,_,_) in enumerate(whole) for v in sites}
    used = set()
    word = {}
    for (sites,indices,_),label in zip(scopes,chosen,strict=True):
        homes = {home[v] for v in sites}
        if len(homes) != 1:
            raise ValueError("one triangle scope crosses extended scope components")
        i = homes.pop()
        if i in used:
            raise ValueError("two triangle scopes occupy the same extended right question")
        used.add(i)
        full = whole[i][0]
        edges = (e for b,side in zip(indices,label,strict=True)
                 for e in full_arms[tuple(map(frozenset,triangle_banks[b]))][side] if e[0] in full)
        design = consistent(edges,full)
        if design is None:
            raise ValueError("the selected old evaluation has no common indexed completion")
        word.update(design)
    if len(used) != len(whole):
        raise ValueError("an extended right question was absent from the triangle")
    return word


def indexed_count_primary(rows,old_word,*,repetitions):
    # Reuse only unsigned index alignment. Identity names leave every physical sign and site intact.
    indexed = remove_indices(signed_bank_weights(rows),omit_connectors=False,
                             match_names=lambda _weights,_scopes,index:{v:v for v in index})
    if len(set(indexed.index.values())) < 60:
        raise ValueError("the complete physical injection uses at least sixty indices")
    views = indexed_bank_views(indexed.weights,indexed.index,5,Fraction(1,8*5**repetitions))
    banks,scopes,relations,union,cuts = indexed_rank_data(views.laws,repetitions)
    original = recover_original(relations,union)
    counts = fixed_cut_occurrences(original,views.laws,relations,union,cuts)
    chosen = closest_scope_choices(original,relations,old_word(counts.elements()))
    return extend_indexed_word(views,banks,scopes,chosen)


def indexed_count_numbered_word(printed,repetitions,old_word=majority_word,*,compare_retained=True):
    """The direct mode keeps binary and exterior shortcuts and uses only the raw indexed primary."""
    if type(repetitions) is not int or repetitions < 4:
        raise ValueError("expected at least four disjoint SAT copies")
    printed = tuple(map(tuple,printed))
    operation = partial(indexed_count_primary,repetitions=repetitions)
    if not compare_retained:
        def direct(received,choose_old_word):
            fits = fits_one_domain(3*len(received),repetitions)
            return closest_numbered_word(received,choose_old_word,read_primary=operation if fits else None)
        return binary_or_retained_numbered_word(printed,old_word,fallback=direct)
    best = binary_or_retained_numbered_word(printed,old_word)
    if best[1] == 0 or not fits_one_domain(3*len(printed),repetitions):
        return best
    trial = closest_numbered_word(printed,old_word,read_primary=operation)
    return min((best,trial),key=lambda pair:pair[1])
