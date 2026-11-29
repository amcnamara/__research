"""Exact transverse BSC overlap and an addressed repetition reader on clean training paths."""

from collections import defaultdict
from fractions import Fraction
from math import comb

import networkx as nx

from cold_parity_prefixes_on_hidden_signed_ladders import restricted_scope_kinds


def repetition_overlap(count, flip):
    """Sum of the two conditional observation masses' pointwise minimum."""
    flip = Fraction(flip)
    if type(count) is not int or count < 0 or not 0 <= flip <= Fraction(1, 2):
        raise ValueError("use a nonnegative count and a flip probability in [0, 1/2]")
    wrong, correct = flip.numerator, flip.denominator-flip.numerator
    return Fraction(sum(comb(count,k)*min(wrong**k*correct**(count-k), wrong**(count-k)*correct**k)
                        for k in range(count+1)), flip.denominator**count)


def clean_path_reads(masks, marked):
    """Return one received record address per edge of a nine-record path joining the mark."""
    _, compressed = restricted_scope_kinds([*masks, marked])
    if any(len(edge) != 2 for edge in compressed):
        raise ValueError("the observations must recover pairs of distinct bundle parities")
    grouped = defaultdict(list)
    for index, endpoints in enumerate(compressed[:-1]):
        grouped[tuple(endpoints)].append(index)
    graph = nx.Graph()
    for edge, records in grouped.items():
        if len(records) == 9:
            graph.add_edge(*edge, address=records[0])
    s,t = compressed[-1]
    if s not in graph or t not in graph or not nx.has_path(graph,s,t):
        raise ValueError("no path of nine-record training scopes joins the queried endpoints")
    vertices = nx.shortest_path(graph,s,t)
    return [graph[a][b]["address"] for a,b in zip(vertices,vertices[1:])]


def predict_with_repeated_path(masks, marked, read_label, confidence_bits=10):
    """Repeat a known-clean edge address; q=1/1025 is the declared independent channel."""
    path = clean_path_reads(masks, marked)
    if type(confidence_bits) is not int or confidence_bits < 1:
        raise ValueError("the confidence exponent must be a positive integer")
    target_bits = confidence_bits + (max(1,len(path))-1).bit_length()
    # The tie-inclusive majority error is at most (64/1025)^r < 2^(-4r).
    repetitions = (target_bits+3)//4
    repetitions += int(repetitions % 2 == 0)
    answer = 0
    for address in path:
        ones = sum(read_label(address) for _ in range(repetitions))
        answer ^= int(2*ones > repetitions)
    return answer, len(path)*repetitions
