"""Test the joined raw-clause edit distance and the repeated game with common component tags."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from random import Random

from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from connected_dilution_of_a_signed_ternary_fork_source import components, connected_mix, ignored_ports
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode
from one_positive_seed_in_the_signed_sat_ring import split_work
from pinning_sparse_exceptions_in_signed_ternary_edge_constraints import is_exchange, sparse_edge_word
from received_ternary_forks_for_choosing_a_sat_root import build_fork_source
from ternary_edge_factors_from_signed_sat_clauses import signed_tables


def parent_roles(parent, prefix=0):
    e = len(parent)//10
    names = []
    for j, row in enumerate(parent):
        if j < e:
            names.append(("work", prefix+j))
        elif j < 7*e:
            names.append(("link", 3*prefix-row[0], row[2] > 0))
        else:
            names.append(("padding", 3*prefix+j-7*e))
    assert len(set(names)) == len(names)
    return names


def literal_seam(hard, easy, mixed):
    left, right, joined = map(table_rows, (hard, easy, mixed))
    parent = split_work(joined)
    target = {role: j for j, role in enumerate(parent_roles(parent))}
    combined = encode(parent)
    aliases = Counter()
    for part, prefix in ((left, 0), (right, len(left))):
        local = split_work(part)
        move = [target[role] for role in parent_roles(local, prefix)]
        def renamed(v):
            j, i = divmod(abs(v)-1, 12)
            out = 12*move[j]+i+1
            return out if v > 0 else -out
        aliases.update(tuple(map(renamed, row)) for row in encode(local).rows)
    actual = Counter(combined.rows)
    removed, inserted = (aliases-actual).total(), (actual-aliases).total()
    assert aliases.total() == actual.total() == 200*(len(left)+len(right))
    assert removed == inserted and 0 < removed <= 200
    sites = Counter(abs(v) for row in actual for v in row)
    assert set(sites.values()) == {5} and sites == Counter(abs(v) for row in aliases for v in row)
    return actual.total(), removed


def fork_checks():
    rng = Random(325107)
    results = []
    for mask, blocks, pad_scopes in ((129, 1, 4), (25, 2, 10), (31, 3, 42)):
        assert not is_exchange(mask)
        formula = tuple((3*k+1, -(3*k+2), 3*k+3) for k in range(blocks))
        tables, _, witness = build_fork_source(formula, mask, dict.fromkeys(range(1, 3*blocks+1), 0))
        hard, easy, mixed = connected_mix(tables, pad_scopes)
        assert len(components(tables)) == blocks and len(components(mixed)) == len(components(hard)) == 1
        variables = {v for scope in mixed for v in scope}
        assert set(Counter(v for s in mixed for v in s).values()) == {2}
        allowed = signed_tables(table_rows(mixed))
        bad = [s for s, m in allowed.items() if not is_exchange(m)]
        assert len(bad) == 12*blocks and len(set(v for s in bad for v in s)) == 3*len(bad)
        assert len(ignored_ports(easy))*2 == len(easy)
        together, separate = table_rows(mixed), table_rows(tables)+table_rows(easy)
        old = dict.fromkeys(variables, 0) | witness
        assert loss(together, old) == loss(separate, old) == 0
        for _ in range(25):
            word = {v: rng.randrange(2) for v in variables}
            assert loss(together, word) == loss(separate, word)
        results.append((mask, blocks, pad_scopes, len(bad), *literal_seam(hard, easy, mixed)))
    return results


def relaxed_no():
    # All eight forbidden corners of one old clause. Removing the forks admits a work solution.
    scope = (1, 2, 3)
    formula = table_rows({scope: 0})
    tables, _, _ = build_fork_source(formula, 129)
    _, _, mixed = connected_mix(tables, 12)
    rows = table_rows(mixed)
    answer, weight = sparse_edge_word(rows, signed_tables(rows), budget=0)
    assert 0 < loss(rows, answer) <= weight
    return len(rows), weight, loss(rows, answer)


def game_value(p, repetitions):
    # Hard questions are the classical CHSH projection game, the easy question has one answer.
    letters = (-1, 0, 1)
    questions = list(product(letters, repeat=repetitions))
    options = {q: [tuple(a) for a in product(*[((0,) if x < 0 else (0, 1)) for x in q])]
               for q in questions}
    neighbors = {r: [j for j, q in enumerate(questions)
                     if all((x < 0) == (y < 0) for x, y in zip(q, r))]
                 for r in questions}
    pair_mass = {r: (p/4)**sum(x >= 0 for x in r)*(1-p)**r.count(-1) for r in questions}
    best = 0
    for answers in product(*(options[q] for q in questions)):
        total = 0
        for r in questions:
            votes = Counter(tuple(a ^ (x*y) if x >= 0 else 0 for x, y, a in zip(questions[j], r, answers[j]))
                            for j in neighbors[r])
            total += pair_mass[r]*max(votes.values())
        best = max(best, total)
    return best


def component_law():
    pure = [Fraction(1), game_value(Fraction(1), 1), game_value(Fraction(1), 2)]
    assert pure[1:] == [Fraction(3, 4), Fraction(5, 8)] and pure[2] > pure[1]**2
    mixtures = []
    for p in map(Fraction, ("1/5", "1/3", "2/5", "3/4")):
        value = game_value(p, 2)
        assert value == sum(comb(2, k)*p**k*(1-p)**(2-k)*pure[k] for k in range(3))
        mixtures.append(value)
    return pure, mixtures


if __name__ == "__main__":
    print("Exact repeated game values at common component tags", component_law())
    print("Connected hard/easy programs and changes in the literal repeated-game inputs", fork_checks())
    print("Input-only relaxed signed word on an unsatisfiable fork source", relaxed_no())
