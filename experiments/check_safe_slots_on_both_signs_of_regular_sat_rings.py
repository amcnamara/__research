"""Apply the unmodified anonymous matching receiver to the regular ring print."""

from collections import Counter
from random import Random

from arbitrary_ternary_clauses_on_independent_square_endpoints import independent_squares
from binary_low_services_on_numbered_sat import BinaryLowSource
from check_arbitrary_words_on_three_neighbor_sat_eliminations import signed_source
from check_propagated_horn_words_on_numbered_sat_squares import old_source
from matched_components_at_the_clause_cutoff import maximum_matching
from variable_rings_with_only_binary_low_scopes import binary_ring_reprint


def receive(raw):
    source = BinaryLowSource(Counter(raw))
    choices = {}
    for low, ends in source.ends.items():
        choices[low] = [(high, s) for high, port in ends
                        for s, allowed in enumerate(source.highs[high].slots) if port & allowed]
    matching, _ = maximum_matching(source.lows, choices)
    word = source.match({})
    assert set(word) == {abs(v) for row in raw for v in row}
    wrong = sum(not any(word[abs(v)] == (v > 0) for v in row) for row in raw)
    assert len(raw) % 30 == 0
    m = len(raw)//30
    assert len(matching) == 5*m and len(source.lows) == 6*m and wrong <= m
    return len(matching), wrong


def exercise(enc, repetitions):
    rng = Random(9531)
    names = sorted({abs(v) for row in enc.rows for v in row})
    totals = []
    for _ in range(repetitions):
        perm = names[:]
        rng.shuffle(perm)
        renamed = {i: j*rng.choice((-1, 1)) for i,j in zip(names, perm)}
        rows = [[renamed[abs(v)]*(1 if v > 0 else -1) for v in row] for row in enc.rows]
        for row in rows:
            rng.shuffle(row)
        rng.shuffle(rows)
        totals.append(receive([tuple(row) for row in rows]))
    print("preprint rows, signed proper rows, matching size and literal losses", len(enc.original),
          len(enc.rows), totals[0][0], [w for _, w in totals], flush=True)


if __name__ == "__main__":
    for opposed in (False, True):
        exercise(binary_ring_reprint(signed_source(opposed)), 8)
    inst = independent_squares([(1, -2, 3)])
    exercise(old_source(inst.size, inst.rows)[-1], 2)
