"""Emit a rising-tag matching/Hall selector with one raw permission left uninverted."""

from dataclasses import dataclass

from check_residue_and_shared_inverters_on_clique_permissions import layer_flags
from check_shared_negations_on_matching_products import dual_rails
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList, invert_sort, sorted_counts
from kleene_matching_on_partial_permissions import augmenting_matcher
from naming_hall_cliques_on_positive_cross_permissions import any_pair, before, cover_clique, meet


@dataclass
class JointWords:
    circuit: GateList
    tag: int
    matching: tuple
    vertices: tuple


def signed_endpoint(c, n, matcher, reported, positive, negative):
    """Compute matching status, matching rails and Hall vertex rails on a signed endpoint."""
    run = dual_rails(c, matcher, negative, positive)
    matched = [run[w] for w in reported]
    perfect = c.one, c.zero
    for i in range(n):
        perfect = meet(c, perfect, any_pair(c, matched[i*n:(i+1)*n]))
    vertices = cover_clique(c, n, positive, negative, matched=matched)
    return perfect, matched, vertices


def join_one_permission(c, unresolved, lower, upper):
    """Complete free inactive fields so each output is increasing in the unresolved bit."""
    (pm0, hall0), match0, vertices0 = lower
    (pm1, hall1), match1, vertices1 = upper
    changes_sign = c.both(pm0, hall1)
    hall_crossing = c.both(unresolved, changes_sign)
    tag = c.either(hall0, hall_crossing)
    # Both matching inputs use the smaller missing graph; both Hall inputs use
    # the smaller permission graph. On a crossing the two inactive fields are extremal.
    matching = tuple(c.either(tag, c.either(c.both(pm1, hi[0]), c.both(changes_sign, lo[0])))
                     for lo, hi in zip(match0, match1, strict=True))
    vertices = tuple(tuple(c.either(c.both(hall0, low), c.both(hall_crossing, high))
                           for low, high in zip(lo, hi, strict=True))
                     for lo, hi in zip(vertices0, vertices1, strict=True))
    return JointWords(c, tag, matching, vertices)


def optional_joint_words(n, unresolved=None):
    """Return positive public outputs. On a Hall input each vertex also has its true negative rail."""
    if n < 1:
        raise ValueError("the shores must be nonempty")
    size = n * n
    if unresolved is None:
        unresolved = size - 1
    if not 0 <= unresolved < size:
        raise ValueError("unknown permission coordinate")
    c = GateList(size)
    fixed = [edge for edge in range(size) if edge != unresolved]
    counts, tape = sorted_counts(c, fixed)
    flags = layer_flags(c, counts, list(range(size)))
    negatives = invert_sort(c, tape, before(c, flags)[1:-1])

    matcher, reported = augmenting_matcher(n, return_witness=True)

    def endpoint(value, opposite):
        positive, negative = list(fixed), list(negatives)
        positive.insert(unresolved, value)
        negative.insert(unresolved, opposite)
        return signed_endpoint(c, n, matcher, reported, positive, negative)

    return join_one_permission(c, unresolved, endpoint(c.zero, c.one), endpoint(c.one, c.zero))
