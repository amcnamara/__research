"""Check unrestricted local prices, both regular-word sections and their original rows."""

from itertools import product

import z3

from check_cut_rounding_on_the_binary_matching_print import hide, source
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import complete_native
from check_unrestricted_faults_on_the_four_even_rainbow_triples import CappedRows, cost
from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
from five_use_sat_with_the_received_majority_rainbow_gauge import PORT, fixed_block
from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import block_word
from inverting_the_fifteen_copy_fixed_phase_matching_print import low_loss_word
from optimal_words_on_unary_anchored_binary_matching_sat import (
    binary_price, mixed_binary_word, optimal_labels, optimal_numbered_word,
)


LABELS = tuple(product(range(2), range(3)))


def check_blocks():
    rows = fixed_block(1).rows
    solver = CappedRows(rows, 0)

    def pins(bank, role, level):
        return tuple((4+6*bank+i) * (1 if a[role] == level else -1)
                     for i, a in enumerate(PORT) if a[role] != (level+2) % 3)

    # Does any satisfied unary block fail to give its two banks the same
    # selected role and level? Neither its roots nor its guards are pinned.
    solver.solver.push()
    for level in range(3):
        fixed = pins(0, 1, level) + pins(1, 1, level)
        solver.solver.add(z3.Or(*(solver.literal(-p) for p in fixed)))
    assert solver.model() is None
    solver.solver.pop()
    for role, level in LABELS:
        for bank in range(2):
            assert (solver.model(pins(bank, role, level)) is not None) == bool(role)
        sheets = [block_word((role,), (level+s) % 3)[0] for s in range(3)]
        assert all(cost(rows, (0, *bits)) == 1-role for bits in sheets)
        assert all(any(bits) for bits in zip(*sheets, strict=True))
    for a, b in product(LABELS, repeat=2):
        sheets = [mixed_binary_word(a, b, s) for s in range(3)]
        assert all(cost(fixed_block(2).rows, (0, *w)) == binary_price(a,b) for w in sheets)
        assert all(any(bits) for bits in zip(*sheets, strict=True))
    print("unrestricted satisfied unary block and 12 pins; 126 literal sheet words and all padding positions")


def make_source(components):
    shores = [[], [], []]
    offset = 0
    for size, cycle in components:
        used = [set() for _ in range(size)]
        for i in range(size-1+cycle):
            u, v = i, (i+1) % size
            color = i % 3
            if color in used[u] or color in used[v]:
                color = next(c for c in range(3) if c not in used[u] | used[v])
            shores[color].append((offset+u, offset+v))
            used[u].add(color)
            used[v].add(color)
        for v, active in enumerate(used):
            for color in set(range(3)) - active:
                shores[color].append((offset+v,))
        offset += size
    return source(shores)


def transfer(size, cycle, states):
    if size == 1:
        return min(3*(1-r) for r, _ in states)
    best = 3*size
    for start in states:
        prices = {start: (1 if cycle else 2)*(1-start[0])}
        for i in range(1, size):
            unary = 1 + int(i == size-1 and not cycle)
            prices = {b: unary*(1-b[0]) + min(c + binary_price(a,b) for a,c in prices.items())
                      for b in states}
        best = min(best, min(p + (binary_price(end,start) if cycle else 0)
                             for end,p in prices.items()))
    return best


def growing_components():
    # Compare the explicit labels against full six-state DP and unrestricted
    # two-role DP (the latter permits intersecting old nominations).
    for size in range(1, 65):
        for cycle in (False, True):
            if size == 1 and cycle:
                continue
            image = make_source(((size, cycle),))
            _, compact = optimal_labels(dict(enumerate(image.source)))
            optimum = size//2 + 2 * (cycle and size % 2 == 1)
            assert compact == transfer(size, cycle, LABELS) == optimum
            assert transfer(size, cycle, ((0,0),(1,0))) == optimum + (not cycle and size % 2 == 0)
    try:
        optimal_labels(dict(enumerate(((0,1),(0,2),(0,3),(1,),(1,),(2,),(2,),(3,),(3,)))))
    except ValueError:
        pass
    else:
        raise AssertionError("a triple with no unary element was silently accepted")
    print("127 growing components through size 64, two independent transfer costs per component")


def exact_compact():
    image = make_source(((4, False),))
    rows = tuple(image.rows())
    assert CappedRows(rows, 1).model() is None
    word = CappedRows(rows, 2).model()
    assert word is not None and cost(rows, word) == 2
    print("all", len(rows), "compact clauses with every variable free: cap 1 UNSAT, cap 2 attained")


def signed_words(geometry, seed, native):
    image = make_source(geometry)
    regular, copies = regularize_five(tuple(image.rows()))
    received, _ = hide(regular, (dict.fromkeys(copies.values(), 0),), seed)
    # The new entry receives just the shuffled, switched regular ternary rows.
    answer = optimal_numbered_word(iter(received))
    chart, _, incumbent_word, incumbent = low_loss_word(received)
    assert cost(received, incumbent_word) == incumbent
    old_names = sorted({v for edge in chart.scopes.values() for v in edge})

    def price(bits):
        return sum(len(row)*abs(sum(bits[v] for v in row)-1) for row in chart.scopes.values())

    old = min((dict(zip(old_names, bits, strict=True)) for bits in product(range(2), repeat=len(old_names))),
              key=price)
    best_old, charged = chart.extend(old)
    assert cost(received, best_old) == charged == 15*price(old)
    assert charged - answer.loss == 15*sum(n % 2 == 0 and not cycle for n, cycle in geometry)
    assert cost(received, answer.word) == answer.loss <= charged <= incumbent
    majority = {v:1^b for v,b in chart.gauge.items()}
    majority_loss = cost(received, majority)
    assert majority_loss == 15*sum(1 if len(e) == 1 else 6 for e in chart.scopes.values())
    assert 32*max(incumbent, majority_loss) < 3*len(received)
    print(geometry, "regular rows, optimum, best old, public old, sign majority:",
          len(received), answer.loss, charged, incumbent, majority_loss, flush=True)
    if native:
        for title, word, expected in (("new",answer.word,answer.loss),
                                      ("best old",best_old,charged),
                                      ("old entry",incumbent_word,incumbent)):
            outcomes = [complete_native(received, word, d) for d in (False,True)]
            assert [item[2] for item in outcomes] == [expected, expected]
            print(title, "two complete native words", outcomes, flush=True)


if __name__ == "__main__":
    check_blocks()
    growing_components()
    exact_compact()
    signed_words(((10,False),), 362211, True)
    signed_words(((1,False),(2,True),(3,True),(2,False)), 362212, False)
