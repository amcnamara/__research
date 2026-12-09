"""Name both certificates on a fixed missing-edge host while preserving its real Hall cliques."""

from dataclasses import dataclass

from check_residue_and_shared_inverters_on_clique_permissions import layer_flags
from forced_changes_of_named_bipartite_matching_witnesses import matching_face, ordinary_selector
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList, invert_sort, sorted_counts
from kleene_matching_on_partial_permissions import augmenting_matcher
from naming_hall_cliques_on_positive_cross_permissions import before
from one_uninverted_permission_for_joint_matching_certificates import (
    JointWords, join_one_permission, signed_endpoint,
)


@dataclass
class FixedHostCircuit:
    optional: tuple
    support: int
    program: JointWords


def zero_inactive(c, endpoint, *, falling_tag=False):
    (perfect, hall), matched, vertices = endpoint
    matching = tuple(c.both(perfect, pair[0]) for pair in matched)
    return JointWords(c, perfect if falling_tag else hall, matching, vertices)


def fixed_host_certificates(n, host, *, fixed_missing=0, free_padding=False, falling_tag=False):
    """Raw positive permissions are indexed by the optional cells of the host in row-major order."""
    size = n * n
    if n < 1 or host < 0 or host.bit_length() > size or fixed_missing < 0 or fixed_missing & ~host:
        raise ValueError('invalid missing-edge host or fixed edge set')
    optional = tuple(e for e in range(size) if (host & ~fixed_missing) >> e & 1)
    c = GateList(len(optional))
    _, support = matching_face(n, host)
    fixed_order = ordinary_selector(n, fixed_missing)
    if fixed_order is not None:
        matching = tuple(c.one if fixed_order[i] == j else c.zero for i in range(n) for j in range(n))
        vertices = ((c.zero, c.one),) * (2 * n)
        program = JointWords(c, c.one if falling_tag else c.zero, matching, vertices)
        return FixedHostCircuit(optional, support, program)

    # An optional cell outside the support is treated as a present missing edge.
    positive = [c.zero if host >> e & 1 else c.one for e in range(size)]
    negative = [c.one if host >> e & 1 else c.zero for e in range(size)]
    used = [(i, e) for i, e in enumerate(optional) if support >> e & 1]
    # Use the single signed evaluation when both conventions already have the same price.
    unresolved = used.pop() if free_padding and not falling_tag and len(used).bit_count() == 1 else None
    raw = [wire for wire, _ in used]
    counts, tape = sorted_counts(c, raw)
    flags = layer_flags(c, counts, list(range(len(raw) + 1)))
    complements = invert_sort(c, tape, before(c, flags)[1:-1])
    for (wire, e), opposite in zip(used, complements, strict=True):
        positive[e], negative[e] = wire, opposite

    matcher, reported = augmenting_matcher(n, return_witness=True)
    if unresolved is None:
        endpoint = signed_endpoint(c, n, matcher, reported, positive, negative)
        program = zero_inactive(c, endpoint, falling_tag=falling_tag)
    else:
        wire, e = unresolved
        positive[e], negative[e] = c.zero, c.one
        lower = signed_endpoint(c, n, matcher, reported, positive, negative)
        positive[e], negative[e] = c.one, c.zero
        upper = signed_endpoint(c, n, matcher, reported, positive, negative)
        program = join_one_permission(c, wire, lower, upper)
    return FixedHostCircuit(optional, support, program)


def signed_projection_certificates(layout):
    """Read the positive target board under a known layout exhibiting both signs of every source bit."""
    n = layout.size
    constant = layout.n * layout.n + 1
    if layout.n < 1 or n < 1 or len(layout.cells) != n*n or any(
            label != constant and abs(label) >= constant for label in layout.cells):
        raise ValueError('invalid signed projection dimensions or source coordinate')
    c = GateList(n*n)
    names = {label: e for e, label in enumerate(layout.cells) if label not in (0, constant)}
    if any(-label not in names for label in names):
        raise ValueError('both polarities of every used source label must occur on the board')
    positive = []
    negative = []
    for e, label in enumerate(layout.cells):
        if label in (0, constant):
            permitted = label == 0
            positive.append(c.one if permitted else c.zero)
            negative.append(c.zero if permitted else c.one)
        else:
            positive.append(e)
            negative.append(names[-label])
    matcher, reported = augmenting_matcher(n, return_witness=True)
    endpoint = signed_endpoint(c, n, matcher, reported, positive, negative)
    return zero_inactive(c, endpoint)
