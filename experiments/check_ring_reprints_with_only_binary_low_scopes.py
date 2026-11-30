"""Compare all-binary-low ring decodings with actual unsatisfied signed clauses."""

from collections import Counter
from itertools import product
from random import Random

import networkx as nx

from binary_low_services_on_numbered_sat import BinaryLowSource
from check_binary_low_services_on_signed_sat_covers import literal_loss
from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source
from variable_rings_with_only_binary_low_scopes import binary_ring_reprint


def clone_price(encoding, bits):
    false_clauses = sum(not any(bits[3*j+r] ^ (lit < 0) for r, lit in enumerate(row))
                        for j, row in enumerate(encoding.original))
    descents = sum(bits[i] > bits[j] for ring in encoding.rings.values()
                   for i,j in zip(ring, ring[1:]+ring[:1]))
    return false_clauses + descents


def scope_check(encoding):
    by_name = {}
    scopes = Counter(tuple(sorted(map(abs, row))) for row in encoding.rows)
    for scope in scopes:
        for name in scope:
            by_name.setdefault(name, []).append(scope)
    graph = nx.Graph()
    for endpoints in by_name.values():
        assert sorted(scopes[end] for end in endpoints) == [2,3]
        assert not graph.has_edge(*endpoints)
        graph.add_edge(*endpoints)
    assert nx.is_connected(graph) and set(dict(graph.degree).values()) == {3}
    assert len(by_name) == 18*len(encoding.original) and len(encoding.rows) == 30*len(encoding.original)
    assert len({tuple(sorted(row,key=abs)) for row in encoding.rows}) == len(encoding.rows)
    model = BinaryLowSource(Counter(encoding.rows))
    assert len(model.forks) == 3*len(encoding.original) and len(model.ternary) == len(encoding.original)
    return set(by_name)


def controls():
    original = tuple(contradictory_source())
    # Flipping only the forced negative pivot row suffices to restore satisfiability.
    yes = tuple((1, 2, 3) if row == (-1, -2, -3) else row for row in original)
    signed = [binary_ring_reprint(parent) for parent in (original, yes)]
    assert {tuple(sorted(map(abs, row))) for row in signed[0].rows} == {
        tuple(sorted(map(abs, row))) for row in signed[1].rows}
    totals = []
    arbitrary = 0
    rng = Random(41631)
    for enc in signed:
        names = scope_check(enc)
        scores = []
        for bits in product((0, 1), repeat=len(enc.rings)):
            word = dict(zip(sorted(enc.rings),bits,strict=True))
            price = literal_loss(enc.original, word)
            full = enc.extend(word)
            assert literal_loss(enc.rows,full) == price and enc.decode(full) == word
            scores.append(price)
            for _ in range(2):
                for v in rng.sample(sorted(names), 7):
                    full[v] ^= 1
                assert literal_loss(enc.original,enc.decode(full)) <= 2*literal_loss(enc.rows,full)
                arbitrary += 1
        for _ in range(300):
            word = {v: rng.randrange(2) for v in names}
            assert literal_loss(enc.original,enc.decode(word)) <= 2*literal_loss(enc.rows,word)
            arbitrary += 1
        totals.append((min(scores),len(enc.rows),len(names)))
    assert totals == [(1,450,270),(0,450,270)]
    # On two repetitions of each original variable, the rounding factor is one.
    two = binary_ring_reprint(((1,-2,3),(-1,2,-3)))
    scope_check(two)
    for bits in product((0,1),repeat=6):
        assert literal_loss(two.rows,two.write_occurrences(bits)) == clone_price(two,bits)
    # At the actual degree five, twenty random clone profiles and every one of
    # the 32768 possible profiles on five distinct corners use literal rows.
    five = binary_ring_reprint(tuple(tuple(-v if h >> j & 1 else v for j,v in enumerate((1,2,3)))
                                     for h in (0, 1, 2, 5, 7)))
    scope_check(five)
    assert all(literal_loss(five.rows,five.write_occurrences(bits)) == clone_price(five,bits)
               for bits in product((0,1),repeat=15))
    for _ in range(20):
        enc = rng.choice(signed)
        bits = [rng.randrange(2) for _ in range(3*len(enc.original))]
        assert literal_loss(enc.rows,enc.write_occurrences(bits)) == clone_price(enc,bits)
    return totals, arbitrary, 64+32768+20


if __name__ == "__main__":
    print("Equal-scope YES/NO, damaged-word bounds, exact incoherent lifts",controls())
