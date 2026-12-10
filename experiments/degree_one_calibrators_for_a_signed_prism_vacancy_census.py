"""Use uncertain signed endpoint votes to infer vacancies on unit-activity, degree-six graphs."""
from dataclasses import dataclass
from fractions import Fraction
from random import Random

import networkx as nx

from a_bounded_vacancy_census_on_degree_six_measured_prisms import pack_census
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from independent_sets_in_binary_measured_planar_sat_prisms import compile_independent_sets
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic


def independent_majority(rates):
    """Exact majority probability with independent, heterogeneous Bernoulli arguments."""
    rates = tuple(map(Fraction, rates))
    if len(rates) % 2 != 1 or any(not 0 <= p <= 1 for p in rates):
        raise ValueError("expected an odd number of Bernoulli rates")
    counts, denominator = [1], 1
    for p in rates:
        yes, total = p.numerator, p.denominator
        new = [0]*(len(counts)+1)
        for j, n in enumerate(counts):
            new[j] += (total-yes)*n
            new[j+1] += yes*n
        counts, denominator = new, denominator*total
    return Fraction(sum(counts[len(rates)//2+1:]), denominator)


def identical_vote_coin(positive, negative, fair=0):
    """Minimax ground-law coin for identical unknown copies and any independent fair pads."""
    total = positive + negative + fair
    if min(positive, negative, fair) < 0 or total % 2 != 1:
        raise ValueError("the signed majority needs an odd number of votes")
    p = Fraction(64, 65)
    endpoint = independent_majority([p]*positive + [1-p]*negative + [Fraction(1,2)]*fair)
    return (Fraction(1, 2) + endpoint)/2


@dataclass
class EndpointCensus:
    printed: object
    pins: dict
    observations: tuple
    targets: tuple
    endpoints: tuple

    def taps(self, high):
        if not 0 <= high <= len(self.endpoints):
            raise ValueError("invalid number of vacancy-oriented reference endpoints")
        votes = self.targets + tuple((names, sign ^ int(j >= high))
                                     for j, (names, sign) in enumerate(self.endpoints))
        names = [name for sites, _ in votes for name in sites]
        if (any(len(sites) != 60 for sites, _ in votes) or len(set(names)) != len(names)
                or not self.pins.keys().isdisjoint(names) or len(votes) % 2 != 1):
            raise ValueError("votes must have disjoint, unpinned sixty-name supports and odd arity")
        return votes


def endpoint_arguments(job, case, pins, target_marks, reference_marks):
    marks = tuple(target_marks) + tuple(reference_marks)
    program = pack_census(job, case, pins, marks)
    boundary = len(target_marks)
    return EndpointCensus(program.printed, pins, program.observations,
                          program.vacancies[:boundary], program.vacancies[boundary:])


def calibrated_ports(graph, vertex, copies, *, prism_side=None):
    if (graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph)
            or any(d > 6 for _,d in graph.degree) or vertex not in graph or copies < 1):
        raise ValueError("expected a simple marked graph of maximum degree six and positive copies")
    position = list(graph).index(vertex)
    target = nx.convert_node_labels_to_integers(graph)
    edges = 3*copies + 1
    union = nx.disjoint_union_all([target]*copies + [nx.path_graph(2)]*edges)
    targets = tuple(i*len(graph)+position for i in range(copies))
    references = tuple(copies*len(graph)+2*i for i in range(edges))
    return compile_independent_sets(union, 0, prism_side), targets, references


def compile_endpoint_census(graph, vertex, copies, *, decorated=False, seed=914773, packed=False):
    job, targets, references = calibrated_ports(graph, vertex, copies)
    rich, _ = triangle_rich_cubic(job.prism)
    case = independent_set_print(rich, decorated, repeats=1 if packed else None, seed=seed)
    pins = physical_pins(case, case.frame(0, Random(seed+1)))
    return endpoint_arguments(job, case, pins, targets, references)


def threshold(copies, high):
    return Fraction(6*copies+1-2*high, 6*copies)


def reconstructed_vacancy(copies, means):
    if copies < 1 or len(means) != 3*copies+2 or any(not 0 <= x <= 1 for x in means):
        raise ValueError("expected one probability per signed calibration")
    for j, mean in enumerate(means):
        if mean >= Fraction(1, 2):
            return max(Fraction(1, 2), min(1, threshold(copies, j)))
    return Fraction(1, 2)


def partition_from_endpoints(graph, copies, samples, prepare, sample_bit):
    """The input graphs, mark roster and signs are all independent of earlier oracle outputs."""
    if samples < 1 or copies < 1:
        raise ValueError("positive sample and copy budgets required")
    remaining, estimate = graph.copy(), Fraction(1)
    for vertex in list(graph):
        case = prepare(remaining, vertex, copies)
        if len(case.targets) != copies or len(case.endpoints) != 3*copies+1:
            raise ValueError("wrong calibration roster")
        means = []
        for j in range(3*copies+2):
            taps = case.taps(j)
            ones = sum(sample_bit(case.printed, case.pins, case.observations, taps) for _ in range(samples))
            means.append(Fraction(ones, samples))
        estimate /= reconstructed_vacancy(copies, means)
        remaining.remove_node(vertex)
    return estimate
