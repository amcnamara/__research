"""Uniform polynomial-size perfect-matching search at the exact shared inversion count."""

from dataclasses import dataclass

from check_residue_and_shared_inverters_on_clique_permissions import layer_flags
from check_shared_negations_on_matching_products import dual_rails
from graphic_nullity_gates_for_bipartite_matching_witnesses import (
    GateList, cycle_rails, invert_sort, skipped_edges, sorted_counts,
)
from kleene_matching_on_partial_permissions import augmenting_matcher


def parity_sum(circuit, a, b):
    """Possible even and odd sums from two independent binary domains."""
    even = circuit.either(circuit.both(a[0], b[0]), circuit.both(a[1], b[1]))
    odd = circuit.either(circuit.both(a[0], b[1]), circuit.both(a[1], b[0]))
    return even, odd


def forest_parity_rails(circuit, n, forest, *, rounds=None):
    """Both rails of the unique all-odd subgraph of an even-component forest.

    Only positive edge bits enter. Missing edges have the fixed domain {0}.
    At each vertex, send each neighbor the two possible values of their edge
    after enforcing odd total degree using messages from all its other neighbors.
    """
    if rounds is None:
        rounds = 2*n
    if rounds < 0:
        raise ValueError('the number of propagation rounds must be nonnegative')
    identity = (circuit.one, circuit.zero)
    domain = [(circuit.one, wire) for wire in forest]
    rows = [tuple(range(i*n, (i+1)*n)) for i in range(n)]
    cols = [tuple(range(j, n*n, n)) for j in range(n)]

    def outgoing(incoming, shore):
        result = [None]*len(forest)
        for edges in shore:
            prefix = [identity]
            for e in edges:
                prefix.append(parity_sum(circuit, prefix[-1], incoming[e]))
            suffix = identity
            for k in reversed(range(len(edges))):
                e = edges[k]
                other_even, other_odd = parity_sum(circuit, prefix[k], suffix)
                result[e] = (other_odd, circuit.both(forest[e], other_even))
                suffix = parity_sum(circuit, incoming[e], suffix)
        return result

    left, right = domain, domain
    for _ in range(rounds):
        left, right = outgoing(right, rows), outgoing(left, cols)
    zero = [circuit.both(a[0], b[0]) for a,b in zip(left, right, strict=True)]
    one = [circuit.both(a[1], b[1]) for a,b in zip(left, right, strict=True)]
    return zero, one


@dataclass
class OptimalMatchingProgram:
    circuit: GateList
    incidence: tuple
    levels: list
    forest: list
    odd_zero: list
    odd_one: list
    cyclic: list
    noncyclic: list
    positive: list
    negative: list


def compile_optimal_matching(n, *, parity_builder=forest_parity_rails):
    """Read ordinary positive edge inputs. Output one named matching on every feasible graph."""
    if n < 1:
        raise ValueError('the shore size must be positive')
    size = n*n
    dimension = (n-1)**2
    circuit = GateList(size)
    edges = list(range(size))
    ends = [(i, n+j) for i in range(n) for j in range(n)]
    skipped, _ = skipped_edges(circuit, ends, edges, 2*n)
    counts, sort_tape = sorted_counts(circuit, skipped)
    levels = layer_flags(circuit, counts, list(range(dimension+1)))
    below = [circuit.zero]
    for flag in levels:
        below.append(circuit.either(below[-1], flag))
    not_skipped = invert_sort(circuit, sort_tape, [below[min(j,dimension+1)] for j in range(1,size+1)])
    forest = [circuit.both(e, keep) for e,keep in zip(edges, not_skipped, strict=True)]
    odd_zero, odd_one = parity_builder(circuit, n, forest)
    cyclic, noncyclic = cycle_rails(circuit, ends, edges, skipped, not_skipped, 2*n)
    positive = [circuit.either(a,b) for a,b in zip(cyclic, odd_one, strict=True)]
    negative = [circuit.both(a,b) for a,b in zip(noncyclic, odd_zero, strict=True)]
    matcher, matching_bits = augmenting_matcher(n, return_witness=True)
    signed = dual_rails(circuit, matcher, positive, negative)
    return OptimalMatchingProgram(circuit, tuple(signed[i][0] for i in matching_bits), levels,
                                 forest, odd_zero, odd_one, cyclic, noncyclic, positive, negative)
