"""Exact observed-mask and fixed-native-proof menu laws for the two public clique shores."""

from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial, perm

from oblivious_deletions_of_complete_bipartite_matching_inputs import (
    harmonic, row_rate, single_matrix_row_law,
)
from width_three_consequences_of_numbered_clique_panels import public_host


def observation_masks(side):
    """Enumerate the one-observation law by a frozen prefix and the remaining row choices."""
    if side < 2:
        raise ValueError("the row-freezing law requires at least two columns")
    normalizer = row_rate(side)
    columns = tuple(range(side))
    complete = (1 << (side*side))-1
    for r in range(side, 1, -1):
        depth = side-r
        for prefix in permutations(columns, depth):
            mask = complete
            free = set(columns)
            for i, j in enumerate(prefix):
                mask -= sum(1 << (side*i+b) for b in free-{j})
                free.remove(j)
            for k in range(2, r+1):
                weight = Fraction(1, k*perm(side, depth)*comb(r, k))/normalizer
                for remaining in combinations(sorted(free), k):
                    erased = sum(1 << (side*depth+b) for b in free-set(remaining))
                    yield mask-erased, weight


def print_missing_mask(side, mask):
    n = 2*side+2
    host = public_host(n)
    graph = []
    for a, b in combinations(range(n), 2):
        if a < side <= b < 2*side:
            graph.append(1 - (mask >> (side*a+b-side) & 1))
        else:
            graph.append(int(b < 2*side))
    return [*host.clauses, *host.printed_permissions(graph)]


def sample_numbered_observation(side, rng):
    """The external observer receives just the actual signed numbered ternaries."""
    return print_missing_mask(side, single_matrix_row_law(side, rng))


def one_proof_success(side):
    return (1-Fraction(1, factorial(side))) / row_rate(side)


def menu_level(side, length):
    if side < 2 or not 1 <= length <= factorial(side):
        raise ValueError("expected a nonempty menu of distinct permutations")
    depth, prefixes = 0, 1
    while depth < side-1 and prefixes*(side-depth) <= length:
        prefixes *= side-depth
        depth += 1
    return depth, prefixes


def best_fixed_menu_success(side, length):
    """Exact maximum sampled coverage of a fixed menu of complete original-labelled proofs."""
    if not length:
        return Fraction()
    depth, prefixes = menu_level(side, length)
    count, extra = divmod(length, prefixes)
    value = sum((harmonic(side-d)-1 for d in range(depth)), Fraction())
    value += harmonic(count) + Fraction(extra, prefixes*(count+1))
    value -= Fraction(length, factorial(side))
    return value / row_rate(side)


def balanced_fixed_menu(side, length):
    if not length:
        return ()
    depth, prefixes = menu_level(side, length)
    count, extra = divmod(length, prefixes)
    columns = tuple(range(side))
    result = []
    for i, prefix in enumerate(permutations(columns, depth)):
        free = sorted(set(columns)-set(prefix))
        for j in free[:count+int(i<extra)]:
            result.append((*prefix, j, *(b for b in free if b != j)))
    assert len(result) == length
    return tuple(result)


def trie_success(side, menu):
    """Price the actual branches offered after each ordered frozen prefix."""
    if not menu:
        return Fraction()
    if any(sorted(p) != list(range(side)) for p in menu):
        raise ValueError("expected permutations of all columns")
    value = Fraction()
    for d in range(side-1):
        children = {}
        for p in menu:
            children.setdefault(tuple(p[:d]), set()).add(p[d])
        direct = sum((harmonic(len(v))-Fraction(len(v), side-d) for v in children.values()),
                     Fraction())
        value += direct / perm(side, d)
    return value / row_rate(side)


def expected_single_sign_floor(side, success):
    """Tail sum for an anytime generator with padded, prefix-consistent readouts."""
    if not 0 <= success <= 1:
        raise ValueError("invalid success probability")
    cap = one_proof_success(side)
    value = Fraction()
    while cap < success:
        value += success-cap
        cap *= 2
    return value
