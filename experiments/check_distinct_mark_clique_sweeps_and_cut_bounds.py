"""Exact graph-vs-count laws, one-sweep cut constants, and a genuine full-degree trace."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random
from unittest.mock import patch

from affine_heat_bath_on_received_signed_marks import PENALTY
from check_weak_filter_on_the_original_marked_sat_lift import DEGREE, log_interval
from equality_sign_queries import rank
import one_signed_affine_sweep_on_switched_cliques as sweep


def edges_of(model):
    edges = {((cell, i), (cell, j)) for cell in model.cells
             for i, j in combinations(range(model.size), 2)}
    return sorted((edges-model.deleted) | model.external)


def tiny_literal_law(model, u):
    edges = edges_of(model)
    n = len(model.cells)*model.size
    masks = [(1 << (a[0]*model.size+a[1])) | (1 << (b[0]*model.size+b[1])) for a, b in edges]
    terms = 0
    distribution = Counter()
    counts = [tuple(((x >> (i*model.size)) & ((1 << model.size)-1)).bit_count()
                    for i in model.cells) for x in range(1 << n)]
    losses = [sum(((a & x).bit_count() % 2) ^ int(edge in model.reversed)
                  for a, edge in zip(masks, edges)) for x in range(1 << n)]
    for x in range(1 << n):
        satisfied = [a for a, edge in zip(masks, edges) if
                     (a & x).bit_count() % 2 == int(edge in model.reversed)]
        for k in range(len(satisfied)+1):
            for frozen in combinations(satisfied, k):
                r = rank(frozen)
                chance = (1-u)**k * u**(len(satisfied)-k) / (1 << (2*n-r))
                for y in range(1 << n):
                    if all(not ((x ^ y) & a).bit_count() % 2 for a in frozen):
                        result = sweep.CliqueSweep(losses[x], losses[y], len(masks), n-1-r,
                                                   counts[x], counts[y])
                        distribution[result] += chance
                        terms += 1
    return distribution, terms


class Branch(Exception):
    pass


class ExactChoices:
    def __init__(self, path):
        self.choices = iter(path)

    def pick(self, outcomes):
        outcomes = [(x, p) for x, p in outcomes if p]
        if len(outcomes) == 1:
            return outcomes[0][0]
        try:
            return next(self.choices)
        except StopIteration:
            raise Branch(outcomes) from None

    def getrandbits(self, k):
        return self.pick([(x, F(1, 1 << k)) for x in range(1 << k)])


def exact_compressed_law(model, u):
    def coin(q, k, rng):
        return rng.pick([(True, q**k), (False, 1-q**k)])

    def count(n, exp, q, rng):
        cut = q**exp
        return rng.pick([(k, comb(n, k)*cut**k*(1-cut)**(n-k)) for k in range(n+1)])

    distribution = Counter()
    leaves = 0
    with patch.object(sweep, "all_closed", coin), patch.object(sweep, "closed_count", count):
        stack = [((), F(1))]
        while stack:
            path, mass = stack.pop()
            try:
                result = model.fair_sweep(ExactChoices(path), u)
            except Branch as branch:
                stack.extend((path+(value,), mass*prob) for value, prob in branch.args[0])
            else:
                distribution[result] += mass
                leaves += 1
    return distribution, leaves


def small_laws():
    model = sweep.SwitchedCliques(3, [(0, 1)], [((0, 0), (1, 0)), ((0, 0), (0, 2))])
    literal, contributions = tiny_literal_law(model, F(1, 2))
    compressed, leaves = exact_compressed_law(model, F(1, 2))
    assert sum(literal.values()) == 1 and literal == compressed
    return len(literal), contributions, leaves


def cut_bounds():
    a = 1-PENALTY
    sigma = F(1, 500)
    assert sigma**2 < F(6, 100)**2 * F(49, 10000) * F(49, 200)
    excess = a*DEGREE*F(94, 100)*F(49, 200) - 1-log_interval(F(100))[1]
    assert excess > 27
    assert 67*(-log_interval(PENALTY)[0]) < log_interval(F(101, 100))[0]
    assert F(DEGREE+1, 5000) > 700
    reset = (1-F(1, 10**6)-70*a)/2
    assert reset>F(498, 1000) and F(999, 1000)*reset>F(497, 1000)
    # Normalization uses the full original edge count per cell, including switched sockets.
    dirty = F(1, 1000)
    collapsed = F(49, 100)
    small = F(70, comb(DEGREE+1, 2))
    wrong = F(501, 1000)*(1-dirty-collapsed) + F(2, 100)*collapsed + dirty + small
    assert wrong < F(267, 1000)
    mu = F(405989817103029675, 144115188075855872)
    b = F(1564232384641751, 144115188075855872)
    gap = F(45, 16) - (mu-b+2*b*F(27, 100)+4*b*(dirty+small))
    assert gap > F(3, 10000)
    return float(excess), float(reset), float(wrong), float(gap)


def original_degree():
    size = DEGREE+1
    model = sweep.SwitchedCliques(size, list(combinations(range(4), 2)),
                                  [((0, 8), (0, 9)), ((1, 10), (1, 11))])
    result = model.fair_sweep(Random(1737))
    assert result.marks == 4*comb(size, 2) and result.fresh_rank == 7
    assert 49*result.marks < 100*result.initial_errors < 51*result.marks
    assert 100*result.final_errors < 26*result.marks
    assert result.final_errors == 6377166090568
    return result


if __name__ == "__main__":
    print("Cut margin, isolated reset probability, marked threshold and native margin", cut_bounds(), flush=True)
    print("Exact complete small laws, affine atoms and exploration leaves", small_laws(), flush=True)
    print("Original-degree switched-clique trace", original_degree())
