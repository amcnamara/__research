"""Price a two-hole finite chart from its five measured bank pairs and their endpoint laws."""

from dataclasses import dataclass
from itertools import combinations, product

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from identifying_left_queries_from_opposite_folded_banks import bank_scopes, consistent
from reading_folded_sat_unions_by_ranked_bank_degrees import fixed_cut_patterns, ranked_bank_cut
from reading_signed_sat_occurrences_from_one_ranked_cut import fixed_cut_occurrences
from recovering_original_clauses_from_repeated_query_evaluations import OriginalClauses


@dataclass
class HolePairRead:
    banks: tuple
    moving: tuple
    removed: frozenset
    common: dict
    union: set
    counts: dict
    selected: tuple


def projected_hole_pair(laws, *, layers=1):
    """Discover the moving triple before using the signed multiplicity readout."""
    banks, scopes = bank_scopes(laws)
    if len(scopes) != 1 or len(banks) != 5:
        raise ValueError("the projected chart requires five queries on one right question")
    sites, indices, local = scopes[0]
    if layers not in (1,2,3) or len(sites) != 257*layers or len(indices) != len(banks):
        raise ValueError("expected complete projected layers of the 257-name roster")
    cut = ranked_bank_cut(sites,local,layers)
    union,_ = fixed_cut_patterns(sites,local,cut.removed,32*layers,32)
    common = {}
    for label in product((0,1),repeat=len(local)):
        word = consistent((e for arms,bit in zip(local,label,strict=True) for e in arms[bit]),sites)
        if word is not None:
            common[label] = word
    if len(common) != 24 or len(union) != 32 or not common.keys() <= union:
        if layers == 2:
            raise ValueError(f"single-pair chart has {len(common)} common labels and {len(union)} in the union")
        raise ValueError("the measured signed chart does not have the two-hole projection")
    triples = []
    for triple in combinations(range(len(local)),3):
        present = {tuple(label[j] for j in triple) for label in common}
        if len(present) == 6:
            triples.append((triple,set(product((0,1),repeat=3))-present))
    if len(triples) != 1:
        raise ValueError("the common signs do not isolate one missing-corner pair")
    moving, holes = triples[0]
    if any(tuple(1-b for b in point) not in holes for point in holes):
        raise ValueError("the two measured missing corners are not opposite")
    rows = tuple(sorted(tuple(-(j+1) if b else j+1 for j,b in zip(moving,h,strict=True)) for h in holes))
    original = OriginalClauses(rows,{indices[j]:j+1 for j in moving},
                               [tuple((j,j+1) for j in range(len(local)))])
    counts = fixed_cut_occurrences(original,laws,[(indices,common)],[union],{frozenset(sites):cut.removed})
    center = majority_word(counts.elements())
    selected = min(common,key=lambda label:(sum(label[j] != center[j+1] for j in moving),label))
    return HolePairRead(tuple(banks),moving,cut.removed,common,union,counts,selected)
