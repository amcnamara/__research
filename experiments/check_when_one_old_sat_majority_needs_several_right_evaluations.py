"""Check the received majority, changed-coordinate counts and strict fixed-center price bounds."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, factorial
from random import Random

import networkx as nx

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from check_odd_right_characters_on_two_numbered_sat_prints import five_neighbor_clauses
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters
from words_for_five_distinct_neighbors_of_a_repeated_sat_pair import FiveNeighborSource


def connected_modules(count, failed):
    if count < 1 or not 0 <= failed <= count:
        raise ValueError("supply a positive module count and an attainable number of missed clauses")
    template = five_neighbor_clauses()
    rows = []
    for i in range(count):
        for j, clause in enumerate(template):
            x, p, q = clause
            if j == 0 and i >= failed:
                x = -x
            target = (i+1) % count if j == 6 else i
            rows.append(((1 if x > 0 else -1)*(63*target+abs(x)),
                         (1 if p > 0 else -1)*(63*i+abs(p)),
                         (1 if q > 0 else -1)*(63*i+abs(q))))
    return rows


def check_source(count, failed):
    rows = connected_modules(count, failed)
    graph = nx.Graph()
    graph.add_edges_from((abs(row[0]), abs(v)) for row in rows for v in row[1:])
    assert nx.is_connected(graph)
    assert len({tuple(sorted(map(abs, row))) for row in rows}) == len(rows) == 105*count
    source = FiveNeighborSource(Counter(rows))
    center = majority_word(rows)
    assert source.cost(center) == failed
    witness, opt = source.complete(dict.fromkeys(source.singletons, 1))
    assert opt == source.cost(witness) == 0

    missed = [row for row in rows if all(center[abs(v)] == (v < 0) for v in row)]
    true = Counter(abs(v) for row in rows for v in row if center[abs(v)] != (v < 0))
    assert all(sorted(true[abs(v)] for v in row) == [3, 3, 4] for row in missed)
    repairs = 0
    if failed <= 4:
        for choices in product(range(3), repeat=failed):
            flips = Counter(abs(row[i]) for row, i in zip(missed, choices, strict=True))
            collision = sum(Fraction((5-flips[v])**2+flips[v]**2, 25) for v in center) / len(center)
            assert collision <= 1-Fraction(failed, 5*len(rows))
            repairs += 1

    rng = Random(302669+count)
    renamed = rng.sample(sorted(center), len(center))
    frame = {v: x if rng.getrandbits(1) else -x for v, x in zip(center, renamed)}
    switched = [tuple(frame[abs(v)] * (1 if v > 0 else -1) for v in row) for row in rows]
    after = majority_word(switched)
    assert all(after[abs(x)] ^ (x < 0) == center[v] for v, x in frame.items())
    assert FiveNeighborSource(Counter(switched)).cost(after) == failed
    assert not SharedRightCharacters(switched, after).patched
    return len(rows), failed, repairs


def fixed_costs():
    # Correct rational comparison at every u with u*v >= 100, without computing
    # exponentially large powers of numerator or denominator.
    assert sum(Fraction(10**j, factorial(j)) for j in range(21)) > 20000
    binomial = [Fraction(comb(15, k)*3**(15-k), 4**15) for k in range(16)]
    reference = sum(sum(binomial[k:])**2 for k in range(1, 16))
    epsilon = Fraction(1, 2**40)
    delta = Fraction(1, 2**25)
    h = 3*epsilon + 5*epsilon/(1-epsilon)
    endpoint_error = Fraction(1, 10000*3**4)
    nearest = (1-epsilon)*(reference - Fraction(15, 2)*(delta+Fraction(1, 20000))
                           - 915*h - 30*endpoint_error)
    odd = 30*Fraction(101, 100)*(Fraction(5, 64)+Fraction(1, 10000))
    assert nearest > Fraction(28167, 10000) > Fraction(45, 16) > odd
    for u in (10500, 26871, 28_000_000_001, 533_333_333_334, 10**18):
        assert Fraction(10500, 105*u)*u == 100
    return reference, float(nearest), float(odd)


if __name__ == "__main__":
    for n, failed in ((1, 1), (3, 0), (3, 1), (7, 2), (9, 4), (32, 32)):
        print("signed degree-five module rows, old loss and checked tie choices", check_source(n, failed))
    print("reference and native losses per pivot", fixed_costs())
