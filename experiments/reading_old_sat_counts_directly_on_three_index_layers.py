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


def indexed_rank_data(laws,repetitions,*,layers=3):
    banks,scopes = bank_scopes(laws)
    relations = []
    union,cuts = [],{}
    if layers not in (2,3):
        raise ValueError("two or three distinct reference indices are required")
    for sites,_,_ in scopes:
        if len(sites)%layers:
            raise ValueError("the raw roster does not contain complete index layers")
        complete_rank_parameters(len(sites)//layers,repetitions)
    if not scopes:
        raise ValueError("no indexed right scope")
    _,common = selector_relations(laws)
    for (sites,indices,arms),(old_indices,words) in zip(scopes,common,strict=True):
        u,d,q,size,rate = complete_rank_parameters(len(sites)//layers,repetitions)
        if old_indices != indices or not words or len(arms) > 3**u*(1 << (1 << u)):
            raise ValueError("the signed index-triangle bank roster is inconsistent")
        removed = frozenset()
        if len(sites) == layers*size:
            labels = set(words)
        else:
            removed = ranked_bank_cut(sites,arms,layers*rate).removed
            labels,_ = fixed_cut_patterns(sites,arms,removed,layers*size//2,q*d)
        if not words.keys() <= labels:
            raise ValueError("a measured common evaluation is missing from the indexed union")
        relations.append((indices,words))
        union.append(labels)
        cuts[frozenset(sites)] = removed
    return banks,scopes,relations,union,cuts


def extend_indexed_word(views,triangle_banks,scopes,chosen,*,reference_sites=None):
    full_arms = {}
    for small,large in views.extended.items():
        if reference_sites is not None:
            small = tuple(frozenset(e for e in side if e[0] in reference_sites and e[1] in reference_sites)
                          for side in small)
        for key,body in ((small,large),(small[::-1],large[::-1])):
            if full_arms.setdefault(key,body) != body:
                raise ValueError("the indexed bank orientations have incompatible extensions")
    _,whole = bank_scopes(full_arms.values())
    home = {v:i for i,(sites,_,_) in enumerate(whole) for v in sites}
    keys = [tuple(map(frozenset,pair)) for pair in triangle_banks]
    if any(key not in full_arms for key in keys):
        raise ValueError("a measured reference bank has no full physical extension")
    used = set()
    word = {}
    for (sites,indices,_),label in zip(scopes,chosen,strict=True):
        if not set(sites) <= home.keys():
            raise ValueError("a reference site is absent from the physical extension")
        homes = {home[v] for v in sites}
        if len(homes) != 1:
            raise ValueError("one triangle scope crosses extended scope components")
        i = homes.pop()
        if i in used:
            raise ValueError("two triangle scopes occupy the same extended right question")
        used.add(i)
        full = whole[i][0]
        edges = (e for b,side in zip(indices,label,strict=True)
                 for e in full_arms[keys[b]][side] if e[0] in full)
        design = consistent(edges,full)
        if design is None:
            raise ValueError("the selected old evaluation has no common indexed completion")
        word.update(design)
    if len(used) != len(whole):
        raise ValueError("an extended right question was absent from the triangle")
    return word


def indexed_count_data(rows,*,repetitions,layers):
    if type(repetitions) is not int or repetitions < 4 or layers not in (2,3):
        raise ValueError("expected a complete repetition of at least four on two or three layers")
    # Reuse only unsigned index alignment. Identity names leave every physical sign and site intact.
    indexed = remove_indices(signed_bank_weights(rows),omit_connectors=False,
                             match_names=lambda _weights,_scopes,index:{v:v for v in index})
    if len(set(indexed.index.values())) < 60:
        raise ValueError("the complete physical injection uses at least sixty indices")
    views = indexed_bank_views(indexed.weights,indexed.index,5,Fraction(1,8*5**repetitions),reference_only=layers==2)
    banks,scopes,relations,union,cuts = indexed_rank_data(views.laws,repetitions,layers=layers)
    original = recover_original(relations,union)
    counts = fixed_cut_occurrences(original,views.laws,relations,union,cuts)
    return counts,original,relations,banks,scopes,indexed,views


def two_layer_occurrence_counts(rows,repetitions):
    """Stop at the integer table before reading any additional fresh index pairs."""
    return indexed_count_data(rows,repetitions=repetitions,layers=2)[0]


def indexed_count_primary(rows,old_word,*,repetitions,layers=3):
    counts,original,relations,banks,scopes,indexed,views = indexed_count_data(rows,repetitions=repetitions,layers=layers)
    chosen = closest_scope_choices(original,relations,old_word(counts.elements()))
    reference_sites = None
    if layers == 2:
        reference_sites = {v for sites,_,_ in scopes for v in sites}
        views = indexed_bank_views(indexed.weights,indexed.index,5,Fraction(1,8*5**repetitions))
    return extend_indexed_word(views,banks,scopes,chosen,reference_sites=reference_sites)


def indexed_count_numbered_word(printed,repetitions,old_word=majority_word,*,compare_retained=True,layers=3):
    """The direct mode keeps binary and exterior shortcuts and uses only the raw indexed primary."""
    if type(repetitions) is not int or repetitions < 4:
        raise ValueError("expected at least four disjoint SAT copies")
    printed = tuple(map(tuple,printed))
    if layers not in (2,3):
        raise ValueError("the indexed count accepts two or three layers")
    operation = partial(indexed_count_primary,repetitions=repetitions,layers=layers)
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
