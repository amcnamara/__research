"""Price a two-hole finite chart from its five measured bank pairs and their endpoint laws."""

from collections import Counter,defaultdict
from dataclasses import dataclass
from itertools import combinations, product

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from identifying_left_queries_from_opposite_folded_banks import bank_scopes, consistent
from reading_folded_sat_unions_by_ranked_bank_degrees import fixed_cut_patterns, ranked_bank_cut
from reading_signed_sat_occurrences_from_one_ranked_cut import fixed_cut_occurrences
from recovering_original_clauses_from_repeated_query_evaluations import OriginalClauses
from reading_signed_counts_from_punctured_sat_banks import endpoint_weights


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


def projected_mass_hole_pair(laws,fresh):
    """Read the two disjoint matched populations of the retained one-pair chart."""
    banks,scopes = bank_scopes(laws)
    if len(scopes) != 1 or len(banks) != 5:
        raise ValueError("the matched chart requires five queries on one question")
    sites,indices,local = scopes[0]
    if len(sites) != 514 or len(indices) != 5:
        raise ValueError("expected two physical layers of the selected 257-name chart")
    moving = []
    weights = None
    for j,arms in enumerate(local):
        key = tuple(map(frozenset,arms))
        if key not in fresh and key[::-1] not in fresh:
            continue
        moving.append(j)
        for law in laws[key if key in laws else key[::-1]]:
            seen = endpoint_weights(law)
            if len(seen) != 2*len(law) or weights is not None and seen != weights:
                raise ValueError("the fresh laws do not give the same weighted perfect matchings")
            if any(seen[a] != seen[b] for a,b,_ in law):
                raise ValueError("a fresh matching crosses its two endpoint masses")
            weights = seen
    if len(moving) != 3 or weights is None or len(set(weights.values())) != 2:
        raise ValueError("three moving queries and two endpoint masses are required")
    moving = tuple(moving)
    for j in moving:
        for arm in local[j]:
            if any(a in weights and b in weights and weights[a] != weights[b] for a,b,_ in arm):
                raise ValueError("a moving support joins different measured populations")
    counts = Counter()
    forbidden = set()
    for mass in sorted(set(weights.values())):
        part = {v for v in weights if weights[v] == mass}
        n = 5*mass*len(part)
        if len(part) != 256 or n.denominator != 1 or not 1 <= n <= 4:
            raise ValueError("the observed population has no integral old multiplicity")
        hole = []
        for j in moving:
            modes = []
            for arm in local[j]:
                neighbors = defaultdict(set)
                for a,b,_ in arm:
                    if a != b and a in part and b in part:
                        neighbors[a].add(b)
                        neighbors[b].add(a)
                mode,votes = Counter(len(neighbors[v]) for v in part).most_common(1)[0]
                if 2*votes <= len(part):
                    raise ValueError("the arm degree has no strict majority on this population")
                modes.append(mode)
            if sorted(modes) != [3,4]:
                raise ValueError("the measured degrees do not split the seven corner groups")
            hole.append(modes.index(4))
        forbidden.add(tuple(hole))
        counts[tuple(-(j+1) if b else j+1 for j,b in zip(moving,hole,strict=True))] += int(n)
    if len(forbidden) != 2 or sum(counts.values()) != 5:
        raise ValueError("the observed populations do not give two distinct signed holes")
    cut = ranked_bank_cut(sites,local,2)
    union,_ = fixed_cut_patterns(sites,local,cut.removed,64,32)
    common = {}
    for z in sorted(union):
        if tuple(z[j] for j in moving) in forbidden:
            continue
        word = consistent((e for arms,b in zip(local,z,strict=True) for e in arms[b]),sites)
        if word is None:
            raise ValueError("the inferred common label fails the measured pair equations")
        common[z] = word
    if len(union) != 32 or len(common) != 24:
        raise ValueError("the inferred signed holes do not give the complete projected table")
    center = majority_word(counts.elements())
    selected = min(common,key=lambda z:(sum(z[j]!=center[j+1] for j in moving),z))
    return HolePairRead(tuple(banks),moving,cut.removed,common,union,counts,selected)
