"""Check intermittent and censored native transcripts on actual signed permission samples."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial, lcm
from random import Random

from check_missing_matchings_in_numbered_half_clique_proof_leaves import (
    CROSS, native_stream, proof_leaves,
)
from coloring_certificates_on_numbered_half_clique_clauses import ColorArm, proof_for_color_plan
from forced_changes_of_named_bipartite_matching_witnesses import mask_of
from native_proof_success_on_row_freezing_permission_samples import (
    balanced_fixed_menu, best_fixed_menu_success, expected_single_sign_floor, observation_masks,
    one_proof_success, print_missing_mask, sample_numbered_observation, trie_success,
)
from oblivious_deletions_of_complete_bipartite_matching_inputs import all_row_streams, row_rate
from signed_instructions_for_numbered_half_clique_proofs import SignedUnits
from width_three_consequences_of_numbered_clique_panels import NumberedCliqueInput, public_host


def exact_law(side):
    states = list(observation_masks(side))
    law = dict(states)
    assert len(law) == len(states) and sum(law.values()) == 1
    return law


def small_laws_and_menus():
    rng = Random(290625)
    comparisons = 0
    summary = []
    for side in (2, 3, 4, 5):
        law = exact_law(side)
        orders = tuple(permutations(range(side)))
        permits = {p: {m for m in law if mask_of(p) & ~m == 0} for p in orders}
        assert all(sum(law[m] for m in group) == one_proof_success(side)
                   for group in permits.values())
        if side <= 4:
            empirical = defaultdict(Fraction)
            histories = 0
            for stream in all_row_streams(side):
                for mask, _, k in stream:
                    empirical[mask] += Fraction(1, k)
                histories += 1
            assert {m: v/(row_rate(side)*histories) for m,v in empirical.items()} == law
        counts = range(len(orders)+1) if side < 5 else (0, 1, 2, 5, 10, 17, 60, 120)
        for length in counts:
            optimum = best_fixed_menu_success(side, length)
            selected = balanced_fixed_menu(side, length)
            assert len(set(selected)) == length
            menus = [selected]
            if side <= 3 or (side == 4 and length <= 4):
                menus.extend(combinations(orders, length))
            else:
                menus.extend(tuple(rng.sample(orders, length)) for _ in range(8))
            for i, menu in enumerate(menus):
                coverage = set().union(*(permits[p] for p in menu))
                measured = sum((law[m] for m in coverage), Fraction())
                assert measured == trie_success(side, menu) <= optimum
                if not i:
                    assert measured == optimum
                comparisons += 1
        assert best_fixed_menu_success(side, factorial(side)//2) == 1
        if side > 2:
            assert best_fixed_menu_success(side, factorial(side)//2-1) < 1
        summary.append((side, len(law), str(one_proof_success(side)),
                        str(expected_single_sign_floor(side, Fraction(1)))))
    return comparisons, summary


def partial_outputs(law, eligible):
    """All partial monotone one-hot reports; other outputs may be entirely malformed."""
    states = sorted(law)
    options = [(-1, *(j for j, legal in enumerate(eligible[m]) if legal)) for m in states]
    comparable = [(i,j) for i, x in enumerate(states) for j,y in enumerate(states[:i])
                  if x & y in (x,y)]
    denom = lcm(*(w.denominator for w in law.values()))
    prices = [int(law[m]*denom) for m in states]
    seen = feasible = optimum = 0
    for assignment in product(*options):
        seen += 1
        if any(assignment[i]>=0 and assignment[j]>=0 and assignment[i]!=assignment[j]
               for i,j in comparable):
            continue
        feasible += 1
        weight = sum(v for v,j in zip(prices, assignment) if j>=0)
        optimum = max(optimum, weight)
    return seen, feasible, Fraction(optimum, denom)


def native_templates():
    host = public_host(8)
    orders = tuple(permutations(range(3)))
    library = {}
    trace_lines = 0
    for p in orders:
        missing = set(zip(range(3), (3+j for j in p)))
        rows = native_stream(host, missing, proof_order=True)
        data = NumberedCliqueInput(rows)
        colors = tuple(range(3)) + tuple(p.index(j) for j in range(3)) + (0, 0)
        cert = proof_for_color_plan(data, (ColorArm(0, colors, frozenset()),))
        leaves, nodes = proof_leaves(cert, rows)
        library[p] = tuple(data.pack(row) for row in leaves)
        trace_lines += nodes
    return orders, library, trace_lines


def physical_sample_success():
    orders, library, nodes = native_templates()
    law = exact_law(3)
    values = {}
    checked = 0
    for mask in sorted(law):
        data = NumberedCliqueInput(print_missing_mask(3, mask))
        valid = []
        for p in orders:
            defects = sum(raw not in data.keys for raw in library[p])
            assert defects == (mask_of(p) & ~mask).bit_count()
            valid.append(defects == 0)
            checked += len(library[p])
        values[mask] = tuple(valid)
    enumerated, feasible, best = partial_outputs(law, values)
    assert best == one_proof_success(3) == Fraction(5, 8)
    assert all(sum(law[m] for m in law if values[m][j]) == best for j in range(6))
    menu_rates = []
    for length in range(7):
        score = max(sum((law[m] for m in law if any(values[m][j] for j in menu)), Fraction())
                    for menu in combinations(range(6), length))
        assert score == best_fixed_menu_success(3, length)
        menu_rates.append(str(score))
    # A positive template indicator for each first-row edge. A multihot result is malformed.
    cyclic = [(0,1,2), (1,2,0), (2,0,1)]
    accepted = set()
    winners = set()
    for m in law:
        outputs = [p for p in cyclic if m >> p[0] & 1]
        if len(outputs) == 1:
            p, = outputs
            assert values[m][orders.index(p)]
            accepted.add(m)
            winners.add(p)
    assert len(winners) == 3 and sum(law[m] for m in accepted) == Fraction(3, 8)
    rng = Random(88132)
    sampled = []
    for _ in range(5):
        data = NumberedCliqueInput(sample_numbered_observation(3, rng))
        edges = dict(zip(combinations(range(8), 2), data.graph))
        m = sum(1 << i for i, e in enumerate(CROSS) if not edges[e])
        assert m in law and sum(all(row in data.keys for row in library[p]) for p in orders) >= 1
        sampled.append(m)
    # This exact three-state chain is in the one-observation law at all three points.
    pa, pb = (0,1,2), (2,1,0)
    three = (511, 510, 508)
    control = {}
    rates = [Fraction() for _ in range(5)]
    for m, weight in law.items():
        data = NumberedCliqueInput(print_missing_mask(3, m))
        offered = [pb, pa] if 2 & m else [pb]
        defects = [sum(row not in data.keys for row in library[p]) for p in offered]
        complete_edges = set().union(*(set(enumerate(p)) for p in offered))
        # Encode the checked proof B's unique final resolution opcode. A second raised
        # opcode is a malformed report. An empty opcode list is the withheld version.
        signs = SignedUnits(data.variables+1)
        bad = signs.inverted(m & 1) & (m >> 1 & 1) & (m >> 2 & 1)
        malformed = ("resolution", "A") if bad else ("resolution",)
        censored = () if bad else ("resolution",)
        good_b = defects[0] == 0
        answers = (good_b, good_b and malformed == ("resolution",),
                   good_b and censored == ("resolution",), not any(defects), min(defects)==0)
        for i, valid in enumerate(answers):
            rates[i] += weight*valid
        control[m] = (len(complete_edges), sum(defects), min(defects), answers)
    assert [control[m][1] for m in three] == [0,1,0]
    assert [control[m][3][0] for m in three] == [True, True, True]
    assert [control[m][3][1] for m in three] == [True, False, True]
    assert rates == [Fraction(5,8), Fraction(1,2), Fraction(1,2), Fraction(1,2), Fraction(3,4)]
    return {"native DAG lines": nodes, "physical leaf lookups": checked,
            "partial labelled reports": (enumerated, feasible, str(best)),
            "fixed menu rates": menu_rates, "clause-only samples": sampled,
            "constant, malformed, withheld, union, external candidate": list(map(str, rates)),
            "early, middle and late reports": [(m, control[m]) for m in three]}


if __name__ == "__main__":
    print("Fixed-menu comparisons and exact single-transcript laws", small_laws_and_menus(), flush=True)
    print("Intermittent original-word reports", physical_sample_success(), flush=True)
