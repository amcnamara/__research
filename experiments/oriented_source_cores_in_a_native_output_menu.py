"""Project an arbitrary set of numbered rows back to its two oriented source subformulas."""

from fractions import Fraction
from math import prod


def oriented_rows(decorated, anchor):
    stride = 7 if decorated else 5
    return tuple(stride*j+anchor for j in range(4))+(3*stride+2+anchor,)


def projected_source_sets(retained, decorated):
    orientations = []
    for anchor in (0,1):
        kit = sum(1<<i for i in oriented_rows(decorated,anchor))
        orientations.append(frozenset(i for i,chosen in enumerate(retained) if chosen & kit == kit))
    return orientations


def minimum_failed_weight(bad_sources, weights, decorated, anchor):
    return sum(min(weights[i][j] for j in oriented_rows(decorated,anchor)) for i in bad_sources)


def symmetrized_miss(counts, bad_oriented):
    return prod(Fraction(5-counts[i],5) for i in bad_oriented)


def round_pair(counts):
    partial = [j for j,value in enumerate(counts) if 0<value<5]
    if len(partial)<2:
        return []
    i,j = partial[:2]
    lo = -min(counts[i],5-counts[j])
    hi = min(5-counts[i],counts[j])
    out = []
    for delta, numerator in ((lo,hi),(hi,-lo)):
        child = list(counts)
        child[i] += delta
        child[j] -= delta
        out.append((Fraction(numerator,hi-lo),tuple(child)))
    return out
