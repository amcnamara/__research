"""Test per-element budgets on the same nine-element mixed NO, using just received names."""

from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from random import Random

from check_the_positive_loss_gap_on_five_use_rainbow_sat import NO, SHORES
from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import matching_image
from reading_a_matching_selection_from_an_arbitrary_signed_sat_word import MatchingWordReader


def run():
    regular, _ = regularize_five(matching_image(SHORES, NO).rows())
    n = max(abs(x) for r in regular for x in r)
    rng = Random(784011)
    names = list(range(1, n+1))
    rng.shuffle(names)
    signed = {j: v if rng.randrange(2) else -v for j, v in enumerate(names, 1)}
    rows = []
    for row in regular:
        renamed = [signed[abs(x)]*(1 if x > 0 else -1) for x in row]
        rng.shuffle(renamed)
        rows.append(tuple(renamed))
    rng.shuffle(rows)

    reader = MatchingWordReader(rows)
    elements, = reader.groups
    elements = sorted(elements)
    scopes = reader.chart.scopes
    variables = sorted({v for scope in scopes.values() for v in scope})
    assert len(elements) == 9 and len(variables) == 6
    choices = [dict(zip(variables, b)) for b in product((0, 1), repeat=len(variables))]
    work, faults = [], []
    for choice in choices:
        errors = [abs(sum(choice[v] for v in scopes[e]) - 1) for e in elements]
        work.append(tuple((1 if len(scopes[e]) == 1 else 2)*d for e, d in zip(elements, errors)))
        faults.append(tuple(int(d > 0) for d in errors))
    assert min(map(sum, faults)) == 2
    # Locate and verify a three-element obstruction directly from the recovered incidence.
    obstruction = next((a, b, c) for a in elements for b in elements for c in elements
                       if a < b and len(scopes[a]) == len(scopes[b]) == 1
                       and set(scopes[c]) == set(scopes[a]+scopes[b]) and len(scopes[c]) == 2)
    assert all(any(f[elements.index(e)] for e in obstruction) for f in faults)

    snapshots = []
    three = next(s for s in combinations_with_replacement(range(64), 3)
                 if all(sum(col) == 1 for col in zip(*(faults[i] for i in s))))
    snapshots.append(("equal block counts", list(three)*5, (5,)))
    # Search a short list for an attainable five-word equalizer. The lower
    # certificate below uses all 64 assignments, including the omitted choices.
    candidates = [i for i, cost in enumerate(work) if sum(cost) <= 6 and max(cost) <= 2]
    five = next(s for s in combinations_with_replacement(candidates, 5)
                if all(sum(col) == 2 for col in zip(*(work[i] for i in s))))
    snapshots.append(("equal row counts", list(five)*3, (6,)))
    # Ten normalized capacity units give the exact lower of six for forward extensions.
    # Find nonnegative dual weights with the given multiset entirely from the signed inverse.
    weights = next(w for w in set(permutations((0, 0, 1, 1, 1, 1, 2, 2, 2)))
                   if all(sum(x*y for x, y in zip(w, c)) >= 4 for c in work))
    assert sum(weights) == 10

    copies = sorted(reader.banks)
    for label, chosen, expected in snapshots:
        selections = {copy: choices[i] for copy, i in zip(copies, chosen, strict=True)}
        word = reader.realize_copy_selections(selections)
        result = reader.decode(word)
        row_count = Counter()
        broken = set()
        for i, row in enumerate(rows):
            owner = reader.row_owner[i]
            if owner is not None and all(word[abs(x)] != (x > 0) for x in row):
                broken.add(owner)
                row_count[owner[1]] += 1
        blocks = Counter(e for copy, e in broken)
        assert [blocks[e] for e in elements] == list(map(sum, zip(*(faults[i] for i in chosen))))
        assert [row_count[e] for e in elements] == list(map(sum, zip(*(work[i] for i in chosen))))
        assert set((blocks if label == "equal block counts" else row_count).values()) == set(expected)
        assert len(result.charges) >= 2 and max(row_count.values()) <= 10
        found = set()
        for e, indices in result.charges.items():
            found.update(indices)
            assert any(reader.row_owner[i-1][1] != e for i in indices)
        assert len(found) == 15*len(result.charges)
        # The uniform-copy law simultaneously bounds every element's failure probability.
        profile, = result.copy_faults
        observed = Counter(e for _, bad in profile for e in bad)
        assert all(observed[e] <= blocks[e] for e in elements)
        print(label, "block loads", sorted(blocks.values()), "work row loads", sorted(row_count.values()),
              "padding losses", result.incoming_loss - result.failed_work_rows,
              "output errors, distinct charges", len(result.charges), len(found), flush=True)
    print("source assignments, certified three-element obstruction, dual denominator and numerator",
          len(choices), len(obstruction), sum(weights), min(sum(x*y for x, y in zip(weights, c)) for c in work))


if __name__ == "__main__":
    run()
