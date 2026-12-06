"""Recover signed unindexed banks and use their actual retained parity equations."""

from collections import defaultdict
from itertools import chain, combinations, product

from charged_quartet_cuts_on_expanding_sat_sources import (
    closest_numbered_word, closest_scope_choices, majority_word, signed_bank_weights,
)
from identifying_left_queries_from_opposite_folded_banks import (
    ObservedBanks, bank_scopes, consistent, selector_relations,
)
from recovering_original_clauses_from_repeated_query_evaluations import recover_original
from removing_copy_indices_from_complete_signed_stars import remove_indices


def rooted_context(star, root):
    """Erase the named endpoint and retain its signed partner, both banks and all slots."""
    return tuple(sorted(tuple(sorted(tuple(sorted(0 if abs(v) == root else v for v in pair))
                                     for pair in bank)) for bank in star))


def signed_profile(links):
    """Compare exact counts with the two possible choices of the root's Boolean frame."""
    direct = tuple(sorted((context, pos, neg) for context, (pos, neg) in links.items()))
    reverse = tuple((key, neg, pos) for key, pos, neg in direct)
    return (reverse, 1) if reverse < direct else (direct, 0)


def match_signed_links(weights, scopes, index):
    """Match layers using one extra injection index; identical links allow any bijection."""
    by_scope = []
    for blocks in scopes:
        by_scope.append({index[min(block)]: block for block in blocks})
    by_star = []
    for star, weight in weights.items():
        placements = {}
        for bank in star:
            for pair in bank:
                for literal in pair:
                    j = index[abs(literal)]
                    if j in placements:
                        raise ValueError("an injection index repeats inside a star")
                    placements[j] = literal
        by_star.append((star, weight, placements))

    signed = {v: v for blocks in by_scope for v in blocks[0]}
    for other in sorted(set(index.values()) - {0}):
        links = defaultdict(lambda: defaultdict(lambda: [0, 0]))
        for star, weight, slots in by_star:
            if (0 in slots) == (other in slots):
                continue
            literal = slots[0] if 0 in slots else slots[other]
            root = abs(literal)
            links[root][rooted_context(star, root)][literal < 0] += weight
        for blocks in by_scope:
            if other not in blocks:
                continue
            bins = []
            for layer in (0, other):
                groups = defaultdict(list)
                for v in sorted(blocks[layer]):
                    if v not in links:
                        raise ValueError("no shared signed context for this pair of indices")
                    profile, flip = signed_profile(links[v])
                    groups[profile].append((v, flip))
                bins.append(groups)
            ref, current = bins
            if ref.keys() != current.keys():
                raise ValueError("the indexed signed context profiles disagree")
            for profile, copies in current.items():
                for (v, a), (base, b) in zip(copies, ref[profile], strict=True):
                    signed[v] = -base if a ^ b else base
    return signed


def retained_relations(supports):
    """Unique old scope domains coincide with their local sets of feasible labels."""
    _, relations = selector_relations(supports)
    return relations, [set(words) for _, words in relations]


def three_seed_words(scope, local):
    """Extend three chosen arms by signed consistency and verify each complete choice."""
    words = {}
    for indices in combinations(range(len(local)), min(3, len(local))):
        for choices in product(range(2), repeat=len(indices)):
            assigned = dict(zip(indices, choices, strict=True))
            seed = tuple(chain.from_iterable(local[i][side] for i, side in assigned.items()))
            if consistent(seed, scope) is None:
                continue
            for i, arms in enumerate(local):
                if i in assigned:
                    continue
                feasible = [side for side, arm in enumerate(arms)
                            if consistent(chain(seed, arm), scope) is not None]
                if len(feasible) != 1:
                    break
                assigned[i] = feasible[0]
            else:
                key = tuple(assigned[i] for i in range(len(local)))
                if key not in words:
                    selected = chain.from_iterable(arms[side] for arms, side in zip(local, key))
                    word = consistent(selected, scope)
                    if word is not None:
                        words[key] = word
    return words


def three_seed_relations(supports):
    """Read all distinct local labels in the three-transversal precision regime."""
    _, scopes = bank_scopes(supports)
    relations = [(indices, three_seed_words(scope, local)) for scope, indices, local in scopes]
    return relations, [set(words) for _, words in relations]


def retained_primary_word(rows, old_word=majority_word, *, read_relations=retained_relations, anchor_size=2,
                          read_supports=None, clause_counts=None, right_exterior=None, right_from_banks=None,
                          right_from_union=None):
    weights = signed_bank_weights(rows)
    unindexed = remove_indices(weights, omit_connectors=False, match_names=match_signed_links)
    observed = ObservedBanks.from_signed_stars(unindexed.weights)
    supports = observed.identify_supports(anchor_size) if read_supports is None else read_supports(observed)
    relations, union = read_relations(supports)
    original = recover_original(relations, union)
    clauses = original.clauses
    if clause_counts is not None:
        clauses = tuple(clause_counts(original, supports, relations, union).elements())
    old = old_word(clauses)
    if sum(f is not None for f in (right_exterior,right_from_banks,right_from_union)) > 1:
        raise ValueError("choose one right-word assembly rule")
    if right_from_union is not None:
        exterior = right_from_union(original, relations, old, supports, union)
    elif right_from_banks is not None:
        exterior = right_from_banks(original, relations, old, supports)
    elif right_exterior is None:
        chosen = closest_scope_choices(original, relations, old)
        exterior = {}
        for label, (_, words) in zip(chosen, relations, strict=True):
            exterior.update(words[label])
    else:
        exterior = right_exterior(original, relations, old)
    return {v: exterior[abs(base)] ^ (base < 0) for v, base in unindexed.signed_name.items()}


def retained_numbered_word(printed, old_word=majority_word):
    """Score each hypothesis on both issued orientations via the existing numbered reader."""
    return closest_numbered_word(printed, old_word, read_primary=retained_primary_word)


def three_seed_numbered_word(printed, old_word=majority_word):
    """Recover an exterior through three-arm seeds and return the best scored native word."""
    def read_primary(rows, rule):
        return retained_primary_word(rows, rule, read_relations=three_seed_relations)

    return closest_numbered_word(printed, old_word, read_primary=read_primary)
