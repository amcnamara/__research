"""Construct a fixed majority of original named parities and infer a partition from independent scalar calls."""

from dataclasses import dataclass
from fractions import Fraction
from random import Random

import networkx as nx

from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from independent_sets_in_binary_measured_planar_sat_prisms import compile_independent_sets
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic


def physical_majority(taps, word):
    votes = sum((sum(word[v] for v in sites)+offset)%2 for sites,offset in taps)
    return int(2*votes > len(taps))


def replica_xor_coin(copies, *, flip=0):
    """A formula-independent quarter-accurate parity coin on independent degree-six replica vacancies."""
    if copies < 1 or flip not in (0,1):
        raise ValueError("expected a positive replica count and a Boolean public padding sign")
    radius = Fraction(63,65)**copies / 4
    p = Fraction(1,2) + (radius if copies%2 else -radius)
    return 1-p if flip else p


@dataclass
class NumberedCensus:
    printed: object
    pins: dict
    observations: tuple
    vacancies: tuple

    def taps(self, boundary):
        """Fixed 2k-1 pairwise-disjoint sixty-name XORs. Exactly k-boundary padding votes are true."""
        k = len(self.vacancies)
        if not 1 <= boundary <= k:
            raise ValueError("the marked replica threshold must lie in 1..k")
        used = set()
        for sites,_ in self.vacancies:
            if len(sites) != 60 or len(set(sites)) != 60 or not used.isdisjoint(sites):
                raise ValueError("the original replica marks must be disjoint sixty-name parities")
            used.update(sites)
        pinned = sorted(self.pins.keys()-used)
        if len(pinned) < 60*(k-1):
            raise ValueError("insufficient known padding bits")
        extra = []
        for i in range(k-1):
            names = tuple(pinned[60*i:60*(i+1)])
            offset = sum(self.pins[v] for v in names)%2 ^ int(i < k-boundary)
            extra.append((names,offset))
        return self.vacancies + tuple(extra)


def pack_census(job, case, pins, marks):
    """The reduction uses its decoder only to produce the public list of physical arguments."""
    decoder = job.decoder(case)
    vacancies = tuple((decoder[v][0], decoder[v][1]^1) for v in marks)
    return NumberedCensus(case.native.printed,pins,job.physical(case),vacancies)


def compile_census(graph, vertex, copies, *, decorated=False, seed=914773, packed=False):
    if not len(graph) or vertex not in graph or copies < 1:
        raise ValueError("expected a marked nonempty graph and at least one copy")
    order = list(graph)
    index = order.index(vertex)
    source = nx.relabel_nodes(graph,{v:i for i,v in enumerate(order)},copy=True)
    union = nx.disjoint_union_all([source]*copies)
    job = compile_independent_sets(union,0)
    rich,_ = triangle_rich_cubic(job.prism)
    case = independent_set_print(rich,decorated,repeats=1 if packed else None,seed=seed)
    pins = physical_pins(case,case.frame(0,Random(seed+1)))
    return pack_census(job,case,pins,[i*len(graph)+index for i in range(copies)])


def vacancy_from_threshold_means(means):
    """Permit arbitrary, even nonmonotone, replies in the unresolved middle of the threshold list."""
    k = len(means)
    if not k or any(not 0 <= p <= 1 for p in means):
        raise ValueError("expected one probability estimate per threshold")
    largest = max([0]+[j for j,p in enumerate(means,1) if 2*p >= 1])
    return max(Fraction(1,2), Fraction(largest,k))


def partition_from_census(graph, copies, failure, prepare, sample_bit):
    """Evaluate the all-vacant chain using only the final noisy bit on each prepared physical argument."""
    failure = Fraction(failure)
    if (graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph)
            or any(d>6 for _,d in graph.degree) or copies < 1 or not 0 < failure < 1):
        raise ValueError("expected a simple maximum-degree-six graph and a probabilistic accuracy request")
    draws = 128*((2*max(1,len(graph))*copies // failure+1).bit_length())
    remaining, estimate = graph.copy(), Fraction(1)
    for vertex in list(graph):
        case = prepare(remaining,vertex,copies)
        means = []
        for boundary in range(1,copies+1):
            taps = case.taps(boundary)
            successes = sum(sample_bit(case.printed,case.pins,case.observations,taps) for _ in range(draws))
            means.append(Fraction(successes,draws))
        estimate /= vacancy_from_threshold_means(means)
        remaining.remove_node(vertex)
    return estimate
