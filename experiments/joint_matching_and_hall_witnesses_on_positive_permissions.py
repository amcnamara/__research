"""One certified output circuit on both signs of the same positive permission host."""

from dataclasses import dataclass

from check_residue_and_shared_inverters_on_clique_permissions import layer_flags
from check_shared_negations_on_matching_products import dual_rails
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList, invert_sort, sorted_counts
from kleene_matching_on_partial_permissions import augmenting_matcher
from naming_hall_cliques_on_positive_cross_permissions import any_pair, before, cover_clique, meet
from shared_inversions_for_maximum_cardinality_matching import change_levels


@dataclass
class JointProgram:
    circuit: GateList
    tag: int
    matching: tuple
    vertices: tuple


def joint_certificates(n, *, free_padding=False, falling_tag=False):
    """The default tag selects a Hall clique. A falling tag selects a missing-edge matching."""
    if n < 1:
        raise ValueError('the matching shores must be nonempty')
    if free_padding and not falling_tag and n <= 2:
        return small_free(n)
    if free_padding and not falling_tag and (n*n).bit_count() == 1:
        return sliced_joint(n)
    edges = list(range(n*n))
    c = GateList(len(edges))
    counts, order = sorted_counts(c, edges)
    flags = layer_flags(c, counts, list(range(len(edges)+1)))
    missing = invert_sort(c, order, before(c, flags)[1:-1])
    search, names = augmenting_matcher(n, return_witness=True)
    run = dual_rails(c, search, missing, edges)
    matched = [run[e] for e in names]
    pm = c.one, c.zero
    for i in range(n):
        pm = meet(c, pm, any_pair(c, matched[i*n:i*n+n]))
    vertices = cover_clique(c, n, edges, missing, matched=matched)
    if free_padding:
        matching = tuple(c.either(pm[1], e[0]) for e in matched)
    else:
        matching = tuple(c.both(pm[0], e[0]) for e in matched)
    return JointProgram(c, pm[0] if falling_tag else pm[1], matching, vertices)


def sliced_joint(n):
    """Leave the change of sign free using the monotone rank |Y|−Hall(Y)."""
    if n < 1:
        raise ValueError('the matching shores must be nonempty')
    size = n*n
    edges = list(range(size))
    c = GateList(size)
    counts, order = sorted_counts(c, edges)
    ordinary, names = augmenting_matcher(n, return_witness=True)
    # Reading the signed row incidences works on every deficient input.
    thresholds = [c.one]
    for k in range(1,size):
        missing = invert_sort(c, order, [c.zero]*k+[c.one]*(size-k))
        run = dual_rails(c, ordinary, missing, edges)
        rows = [c.fold(14, (run[names[i*n+j]][0] for j in range(n)), 0) for i in range(n)]
        perfect = c.fold(8, rows, 1)
        thresholds.append(c.either(counts[k+1], c.both(counts[k],perfect)))
        del run
    flags = layer_flags(c, thresholds, list(range(size)))
    below = before(c, flags)
    tag = c.fold(14, (c.both(flag,counts[r+1]) for r,flag in enumerate(flags)),0)
    # On the matching sign m=r. On the Hall sign m=r+1.
    small_missing = invert_sort(c, order, below[1:])
    large_missing = invert_sort(c, order, below[:-1])
    small = dual_rails(c, ordinary, small_missing, edges)
    matching = tuple(c.either(tag, small[w][0]) for w in names)
    del small
    hall = cover_clique(c, n, edges, large_missing)
    vertices = tuple((c.both(tag,yes), c.both(tag,no)) for yes,no in hall)
    return JointProgram(c,tag,matching,vertices)


def small_free(n):
    """Complete explicitly selected outputs on one- and two-row hosts with ignored padding."""
    c = GateList(n*n)
    if n == 1:
        return JointProgram(c, 0, (c.one,), ((0,c.zero),(0,c.zero)))
    # A matching mask occupies bits 0..3. Vertices of a Hall word occupy bits 4..7.
    selected = (9,6,9,208,9,112,9,112,6,6,176,176,224,112,224,112)
    words = []
    for w in selected:
        words.append(w if w < 16 else (w | 15 | 256))
    levels = change_levels(words)
    assert levels[-1] == 3
    terms = [c.one]
    for g in range(1,16):
        bit = g & -g
        terms.append(c.both(terms[g^bit],bit.bit_length()-1))
    thresholds = [c.one, *(c.fold(14,(terms[g] for g,r in enumerate(levels) if r>=t),0)
                            for t in range(1,4))]
    flags = layer_flags(c,thresholds,list(range(4)))
    active = [c.both(term,flags[r]) for term,r in zip(terms,levels,strict=True)]
    def upward(test):
        return c.fold(14,(active[g] for g,w in enumerate(words) if test(w)),0)
    matching = tuple(upward(lambda w: w >> e & 1) for e in range(4))
    vertices = tuple((upward(lambda w: w >> e & 1),
                      upward(lambda w: w & 256 and not (w >> e & 1))) for e in range(4,8))
    return JointProgram(c, upward(lambda w:w & 256), matching, vertices)


def diagonal_coface(n, *, free_padding):
    """All off-diagonal permissions are present. Report the fixed permutation or a legal star."""
    if n < 1:
        raise ValueError('a coface needs at least one diagonal')
    c = GateList(n)
    counts, order = sorted_counts(c, list(range(n)))
    start = int(free_padding)
    flags = layer_flags(c, counts, list(range(start,n+1)))
    neg_sorted = [c.zero]*start + before(c,flags)[1:-1]
    negative = invert_sort(c,order,neg_sorted)
    first = []
    none_before = c.one
    for i in range(n):
        first.append(c.both(i,none_before))
        none_before = c.both(none_before,negative[i])
    enabled = counts[1]
    present = c.one if free_padding else flags[0]
    matching = tuple(present if i==j else c.zero for i in range(n) for j in range(n))
    # The left shore is always selected on a Hall answer and the output includes one right vertex.
    stars = tuple([enabled]*n+first)
    return c,enabled,matching,stars
