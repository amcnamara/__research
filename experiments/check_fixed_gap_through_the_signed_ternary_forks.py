"""Check the loss map through the two-use fork program and the actual direct split and ring."""

from collections import Counter
from itertools import combinations, product
from random import Random

import networkx as nx

from check_nonlinear_edge_tables_and_named_horn_roots import table_rows
from check_signed_ring_loss_on_two_scope_sat_reductions import loss
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode, literal_row
from many_retained_horn_heads_on_a_direct_signed_split import lift_split_work, rounded_split_work
from one_positive_seed_in_the_signed_sat_ring import split_work
from received_ternary_forks_for_choosing_a_sat_root import build_fork_source
from ternary_edge_factors_from_signed_sat_clauses import SPECIAL_SHIFTS, matching_tables


def misses(tables, word):
    return sum(not (mask >> sum(word[v] << j for j, v in enumerate(scope)) & 1)
               for scope, mask in tables.items())


def splice_with_read_fixed(tables, read, first, second):
    """Try either endpoint word independently on each differing component outside the old read."""
    differing = {v for v in first if first[v] != second[v]}-set(read.values())
    graph = nx.Graph()
    graph.add_nodes_from(differing)
    local = []
    for s, mask in tables.items():
        sensitive = [v for j, v in enumerate(s) if v in differing and any(
            ((mask >> x) ^ (mask >> (x ^ (1 << j)))) & 1 for x in range(8))]
        graph.add_edges_from(combinations(sensitive, 2))
        local.append((s, mask, sensitive))
    components = list(nx.connected_components(graph))
    owner = {v: i for i, group in enumerate(components) for v in group}
    affected = [{} for _ in components]
    for s, mask, names in local:
        if names:
            affected[owner[names[0]]][s] = mask
    word = dict(first)
    for group, constraints in zip(components, affected):
        before = misses(constraints, word)
        for v in group:
            word[v] = second[v]
        if misses(constraints, word) > before:
            for v in group:
                word[v] = first[v]
    return word


def all_layers():
    allowed = matching_tables().keys() | SPECIAL_SHIFTS.keys()
    forbidden = sorted(set(range(1, 256))-allowed)
    occurrences = bounded = sharp = 0
    rng = Random(813532)
    for i, mask in enumerate(forbidden):
        formula = ((1, 2, 3), (-1, -2, 3))
        degree = 2
        for bits in product(range(2), repeat=3):
            old = dict(enumerate(bits, 1))
            tables, read, lifted = build_fork_source(formula, mask, old)
            work = table_rows(tables)
            wrong = loss(formula, old)
            assert all(lifted[p] == old[v] for v, p in read.items())
            assert misses(tables, lifted) == loss(work, lifted) == 3*wrong
            h = 8-mask.bit_count()
            m, n = len(formula), len(old)
            assert len(work) == (18*h+381)*m-(2*h+24)*n
            counts = Counter(abs(v) for row in work for v in row)
            assert max(counts.values()) <= 10 and min(counts.values()) >= 2
            changed = dict(lifted)
            for v in rng.sample(sorted(lifted), 1+i % 7):
                changed[v] ^= 1
            x = {v: changed[p] for v, p in read.items()}
            assert loss(formula, x) <= degree*misses(tables, changed)
            bounded += 1
            occurrences += len(work)
        delta = 1+i % 9
        formula = tuple((1, 2*j+2, 2*j+3) for j in range(delta))
        old = {abs(v): 0 for r in formula for v in r}
        tables, read, false_lift = build_fork_source(formula, mask, old)
        _, _, true_lift = build_fork_source(formula, mask, old | {1: 1})
        mixed = splice_with_read_fixed(tables, read, false_lift, true_lift)
        assert loss(formula, {v: mixed[p] for v, p in read.items()}) == delta
        assert misses(tables, mixed) == 1
        sharp += 1
    return len(forbidden), bounded, occurrences, sharp


def actual_signed_layers():
    formula = tuple(literal_row((1, 2, 3), k) for k in range(8))
    yes = formula[:-1]+(formula[0],)
    word = {1: 1, 2: 1, 3: 1}
    mask = 129
    real, read, old = build_fork_source(formula, mask, word)
    feasible, _, good = build_fork_source(yes, mask, word)
    work, positive = table_rows(real), table_rows(feasible)
    assert [tuple(map(abs, r)) for r in work] == [tuple(map(abs, r)) for r in positive]
    split, split_yes = split_work(work), split_work(positive)
    assert [tuple(map(abs, r)) for r in split] == [tuple(map(abs, r)) for r in split_yes]
    z = lift_split_work(work, old)
    z_yes = lift_split_work(positive, good)
    rings = encode(split)
    assert loss(split, z) == 3 and loss(split_yes, z_yes) == 0
    raw = rings.extend(z)
    assert loss(rings.rows, raw) == 3
    rng = Random(752553)
    for k in (0, 1, 8, 32, 128):
        touched = dict(raw)
        for v in rng.sample(sorted(raw), k):
            touched[v] ^= 1
        s = rings.decode(touched)
        u = rounded_split_work(work, s)
        x = {v: u[p] for v, p in read.items()}
        raw_loss, split_loss, local, source = loss(rings.rows, touched), loss(split, s), loss(work, u), loss(formula, x)
        assert source <= 8*local and local <= 5*split_loss and split_loss <= 2*raw_loss
    return len(work), len(split), len(rings.rows), len(raw), 5


if __name__ == "__main__":
    print("All forbidden masks, scored lifts, literal rows and sharp degree charges", all_layers(), flush=True)
    print("Actual opposite signings, direct split, ring and perturbation comparisons", actual_signed_layers())
