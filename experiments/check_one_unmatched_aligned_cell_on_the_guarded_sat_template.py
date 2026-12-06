"""Check a split physical realization of the coherent 257-clause obstruction."""

from collections import Counter, defaultdict
from itertools import product
from random import Random

import networkx as nx
import z3

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from closing_five_occurrence_guarded_sat_split_profiles import split_certificate
from forcing_four_literal_clauses_on_five_neighbor_sat_cells import FOUR, regularize_pair_requests, split_formula
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from matched_components_at_the_clause_cutoff import maximum_matching
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from physical_sat_words_from_one_unmatched_aligned_cell import SingleDefectSource, own_component, single_defect_triangle_words
from reading_binary_low_services_from_supported_triangles import numbered_triangle_services
from words_for_five_distinct_neighbors_of_a_repeated_sat_pair import FiveNeighborSource, true_at


def split_occurrences(four, seed):
    """Give every degree-five root a private second alias linked in a distinct anchor row."""
    rng = Random(seed)
    uses = defaultdict(list)
    for i, row in enumerate(four):
        for lit in row:
            uses[abs(lit)].append(i)
    high = [v for v, cells in uses.items() if len(cells) == 5]
    for neighbors in uses.values():
        rng.shuffle(neighbors)
    rng.shuffle(high)
    anchors, by_row = maximum_matching(high, uses)
    assert len(anchors) == len(high)
    fresh = max(uses)
    changed = {}
    extra = {}
    for v, anchor in anchors.items():
        fresh += 1
        extra[anchor] = v, fresh
        other = [i for i in uses[v] if i != anchor]
        for i in rng.sample(other, 2):
            changed[i, v] = fresh
    result = []
    for i, row in enumerate(four):
        if i in by_row:
            designated, new = extra[i]
        else:
            designated = abs(rng.choice(row))
            fresh += 1
            new = fresh
        literals = []
        for lit in row:
            v = abs(lit)
            first = changed.get((i, v), v) * (1 if lit > 0 else -1)
            if v == designated:
                double = first, new * (1 if lit > 0 else -1)
            else:
                literals.append(first)
        result.append(tuple(literals) + double)
    assert max(Counter(abs(v) for r in result for v in r).values()) <= 4
    return result


def literal_controls():
    four, deletion_words = split_formula(FOUR, 4)
    uses = Counter(abs(v) for row in four for v in row)
    assert (len(four), len(uses), max(uses.values())) == (257, 256, 5)
    symbols = {v: z3.Bool("logical_%d" % v) for v in uses}
    solver = z3.Solver()
    for row in four:
        solver.add(z3.Or([symbols[abs(lit)] == (lit > 0) for lit in row]))
    assert solver.check() == z3.unsat
    for i, word in enumerate(deletion_words):
        assert [j for j, row in enumerate(four) if not any(true_at(lit, word) for lit in row)] == [i]
    total = 0
    archive = None
    for seed in range(12):
        requests = split_occurrences(four, seed)
        compiled = regularize_pair_requests(requests)
        source = SingleDefectSource(Counter(compiled.rows))
        roots, equations = source.aligned_system()
        incidence = {i: list(map(abs, row)) for i, row in equations.items()}
        assert len(set(map(abs, roots.values()))) == 256
        assert len(equations) == 257 and all(len(row) == 4 for row in equations.values())
        assert len(maximum_matching(equations, incidence)[0]) == 256
        assert max(Counter(v for row in incidence.values() for v in row).values()) == 5
        graph = nx.Graph((~i, abs(lit)) for i, row in enumerate(compiled.rows) for lit in row)
        assert nx.is_connected(graph)
        assert set(Counter(abs(v) for row in compiled.rows for v in row).values()) == {5}
        assert len(source.active) == 257
        word = source.old_word()
        assert source.cost(word) == 0
        coherent_bits = defaultdict(set)
        for v, root in roots.items():
            coherent_bits[abs(root)].add(word[v] ^ (root < 0))
        assert any(len(values) == 2 for values in coherent_bits.values())
        baseline = source.fit()
        total += baseline.loss
        if archive is None:
            archive = (seed, compiled)
    assert archive is not None
    return total, archive


def small_matchings():
    # Five cells share four roots. Each of two selected rows uses its own physical
    # alias of root one, optionally as a double, with independent signs.
    trials = positives = 0
    for signs in product((1, -1), repeat=5):
        for double_rows in ((), (0,), (0, 1), (0, 3)):
            requests = {}
            for i, sign in enumerate(signs):
                terms = (sign * (1 if i % 2 else 5),)
                if i in double_rows:
                    terms += (sign * 6,)
                requests[i] = {1: terms}
                for v in (2, 3, 4):
                    requests[i][v] = (v if (i + v) % 3 else -v,)
            possible = any(all(any(all((bits[abs(lit)-1] ^ (lit < 0)) for lit in term)
                                       for term in row.values()) for row in requests.values())
                           for bits in product((0, 1), repeat=6))
            chosen = own_component(requests)
            assert (chosen is not None) == possible
            positives += possible
            trials += 1
    # Expose infeasible inputs as well, using the sixteen corners of four roots
    # would exceed one deficiency. A shortest obstruction here is a signed path
    # between two opposite units, with an optional physical split at either end.
    for left, right in product((1, 4), (3, 5)):
        chain = {0: {1: (left,)}, 1: {1: (-1,), 2: (2,)},
                 2: {2: (-2,), 3: (3,)}, 3: {3: (-right,)}}
        assert (own_component(chain) is not None) == ((left, right) != (1, 3))
        trials += 1
        positives += (left, right) != (1, 3)
    return trials, positives


def native_words(compiled):
    rng = Random(44092)
    alphabet = sorted({abs(v) for row in compiled.rows for v in row})
    names = dict(zip(alphabet, rng.sample(alphabet, len(alphabet)), strict=True))
    names = {v: n if rng.randrange(2) else -n for v, n in names.items()}
    old = [tuple(names[abs(v)] * (1 if v > 0 else -1) for v in row) for row in compiled.rows]
    rng.shuffle(old)
    frames, measurements, indices = triangle_inventory(old, 3911)
    raw = ordinary_rows(tuple(enumerate(frames)))
    switches = {abs(v) for row in raw for v in row}
    switches = {v for v in sorted(switches) if rng.randrange(2)}
    raw = [tuple(-v if abs(v) in switches else v for v in row) for row in raw]
    print("old rows, stars, supported truth checks, distinct index colors:",
          len(old), len(frames), measurements, indices, flush=True)
    for decorated in (False, True):
        _, _, blocks = print_native(raw, decorated)
        printed = [row[::-1] for block in blocks for row in block]
        del blocks
        rng.shuffle(printed)
        found = single_defect_triangle_words(printed)
        assert found and found.old_loss == found.shared_cost == 0 and found.costs == (0, 0)
        assert all(literal_score(printed, word) == 0 for word in found.words)
        assert found.length == 1 and sum(found.clauses.values()) == len(old)
        previous = FiveNeighborSource(found.clauses)
        old_fit = previous.fit()
        print("native rows, recovered length, two losses, older center loss:",
              len(printed), found.length, found.costs, old_fit.loss, flush=True)
        def coherent_matching(counts):
            model = FiveNeighborSource(counts)
            roots, eq = model.aligned_system()
            inc = {i: tuple(map(abs, row)) for i, row in eq.items()}
            match, _ = maximum_matching(eq, inc)
            values = {abs(root): 0 for root in roots.values()}
            for i, root in match.items():
                values[root] = int(root in eq[i])
            word, cost = model.complete({v: true_at(root, values) for v, root in roots.items()})
            assert cost == 1
            return word

        del found
        coherent = numbered_triangle_services(printed, coherent_matching, lengths=[1], source_type=FiveNeighborSource)
        assert coherent.old_loss == 1 and coherent.shared_cost == 2
        assert tuple(literal_score(printed, word) for word in coherent.words) == coherent.costs
        print("best coherent old loss and its two native losses:", coherent.old_loss, coherent.costs, flush=True)
        del coherent
        del printed


if __name__ == "__main__":
    print("invariant:", split_certificate(), "physical service controls:", small_matchings(), flush=True)
    missed, (seed, fixture) = literal_controls()
    print("older loss across twelve 257-clause splits, replay seed:", missed, seed, flush=True)
    native_words(fixture)
