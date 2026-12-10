"""Positive matching/Hall outputs with both directions of an internal pair left raw."""

from check_residue_and_shared_inverters_on_clique_permissions import layer_flags
from forced_changes_of_named_bipartite_matching_witnesses import matching_face
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList, invert_sort, sorted_counts
from joint_certificates_on_fixed_bipartite_hosts import FixedHostCircuit
from joint_words_on_an_installed_augmenting_path_host import arc_cell, path_host
from kleene_matching_on_partial_permissions import augmenting_matcher
from naming_hall_cliques_on_positive_cross_permissions import before
from one_uninverted_permission_for_joint_matching_certificates import JointWords, signed_endpoint


def opposite_arc_words(n, arcs, first, second):
    """Rising Hall tag and free inactive fields; inputs are positive permissions in cell order."""
    host, fixed = path_host(n, arcs)
    optional = tuple(i for i in range(n*n) if (host ^ fixed) >> i & 1)
    e, f = arc_cell(n, first, second), arc_cell(n, second, first)
    if e not in optional or f not in optional:
        raise ValueError("both opposite internal arcs must be optional")

    circuit = GateList(len(optional))
    outside = [(i, cell) for i, cell in enumerate(optional) if cell not in (e, f)]
    outside_wires = [i for i, _ in outside]
    counts, tape = sorted_counts(circuit, outside_wires)
    flags = layer_flags(circuit, counts, list(range(len(outside) + 1)))
    opposites = invert_sort(circuit, tape, before(circuit, flags)[1:-1])
    positive = [circuit.zero if host >> cell & 1 else circuit.one for cell in range(n*n)]
    negative = [circuit.one if host >> cell & 1 else circuit.zero for cell in range(n*n)]
    for (wire, cell), opposite in zip(outside, opposites, strict=True):
        positive[cell], negative[cell] = wire, opposite

    matcher, reported = augmenting_matcher(n, return_witness=True)

    def endpoint(value_e, value_f):
        for cell, permitted in ((e, value_e), (f, value_f)):
            positive[cell], negative[cell] = ((circuit.one, circuit.zero) if permitted
                                               else (circuit.zero, circuit.one))
        return signed_endpoint(circuit, n, matcher, reported, positive, negative)

    (_, hall00), _, vertices00 = endpoint(False, False)
    (pm01, hall01), matching01, vertices01 = endpoint(False, True)
    (pm10, hall10), matching10, vertices10 = endpoint(True, False)
    (pm11, _), matching11, _ = endpoint(True, True)

    # Each nonconstant slice is one of the two raw permissions. A word taken at the
    # least Hall or greatest matching input of that slice stays legal on its whole side.
    choose_e = circuit.both(pm01, hall10)
    choose_f = circuit.both(pm10, hall01)
    hall_e = circuit.both(choose_e, optional.index(e))
    hall_f = circuit.both(choose_f, optional.index(f))
    tag = circuit.fold(14, (hall00, hall_e, hall_f), 0)
    matching = tuple(circuit.fold(14, (tag, circuit.both(pm11, m11[0]),
                                        circuit.both(choose_e, m01[0]),
                                        circuit.both(choose_f, m10[0])), 0)
                     for m11, m01, m10 in zip(matching11, matching01, matching10, strict=True))
    vertices = tuple(tuple(circuit.fold(14, (circuit.both(hall00, a), circuit.both(hall_e, b),
                                              circuit.both(hall_f, d)), 0)
                           for a, b, d in zip(v00, v10, v01, strict=True))
                     for v00, v10, v01 in zip(vertices00, vertices10, vertices01, strict=True))
    _, support = matching_face(n, host)
    return FixedHostCircuit(optional, support, JointWords(circuit, tag, matching, vertices))
