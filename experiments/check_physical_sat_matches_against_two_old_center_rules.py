"""Compare a physical matching with the signed coherent and conditional old SAT services."""

from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import comb
from random import Random

import networkx as nx
from networkx.utils import UnionFind

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from check_one_unmatched_aligned_cell_on_the_guarded_sat_template import split_occurrences
from check_physical_sat_words_on_the_235_and_404_clause_sources import seven_atom_template
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from forcing_four_literal_clauses_on_five_neighbor_sat_cells import regularize_pair_requests
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from one_supported_opposition_triangle_per_old_clause import triangle_inventory
from ordinary_sat_from_five_neighbor_conflict_components import compile_conflict_components, matching_deficit
from physical_words_from_logarithmic_sat_matching_deficiency import ConflictTreeSource, conflict_triangle_words
from signed_sat_words_from_clause_variable_splits import split_triangle_words


def centered_block():
    helpers = (1, 2, 3)
    a, b, c, d, e = 4, 5, 6, 7, 8
    rows = [(a, b, c, d, e)]
    last = e

    def append_leaf(*prescribed):
        nonlocal last
        free = tuple(range(last+1, last+6-len(prescribed)))
        last += len(free)
        rows.append(prescribed + free)
        return free[0]

    for x in helpers:
        append_leaf(-x)
        append_leaf(-x)
    attach = rows[1][1]
    left_link = append_leaf(-a)
    right_link = append_leaf(-a)
    for _ in range(3):
        append_leaf(-b)
    for x in helpers:
        append_leaf(-c, x)
    for _ in range(3):
        append_leaf(-d)

    # Glue a leaf singleton to a spare physical use in the coherent obstruction.
    # At least one opposite occurrence keeps a genuine signed conflict at this port.
    hard = split_occurrences(seven_atom_template(), 22)
    aligned = UnionFind()
    for row in hard:
        aligned.union(*map(abs, row[-2:]))
    uses = Counter(aligned[abs(v)] for row in hard for v in row[:-1])
    signs = Counter(v for row in hard for v in row)
    port = next(v for v in sorted({abs(lit) for lit in signs}) if signs[v] and signs[-v] and
                signs[v]+signs[-v] < 4 and uses[aligned[v]] < 5)

    def link(lit):
        v = attach if abs(lit) == port else last + abs(lit)
        return v if lit > 0 else -v

    rows.extend(tuple(map(link, row)) for row in hard)
    return rows, left_link, right_link


def connected_requests(copies):
    block, left, right = centered_block()
    last = max(abs(lit) for row in block for lit in row)
    # All small named control bits are exposed before the as-yet-unfixed private leaves.
    def spell(i, lit):
        v = abs(lit)
        if v == left and i:
            return -spell(i-1, right if lit > 0 else -right)
        name = 8*i+v if v <= 8 else 8*copies + i*last + v
        return name if lit > 0 else -name

    return [tuple(spell(i, lit) for lit in row) for i in range(copies) for row in block]


def ordered_margins():
    rows = centered_block()[0][:18]
    size = len({abs(lit) for row in rows for lit in row})
    cache = {}

    def numerator(prefix, v, bit):
        def twice_true(lit):
            if abs(lit) == v:
                return 2*(bit ^ (lit < 0))
            if abs(lit) in prefix:
                return 2*int(lit < 0)
            return 1
        total = 0
        for row in rows:
            a, b, c, d, e = map(twice_true, row)
            total += (2-a)*(2-b)*(2-c)*(4-d*e)
        return total

    def gaps(order):
        prefix = frozenset()
        result = []
        for v in order:
            if (prefix, v) not in cache:
                cache[prefix, v] = numerator(prefix, v, 1)-numerator(prefix, v, 0)
            result.append(cache[prefix, v])
            prefix = prefix | {v}
        return result

    headers = tuple(range(1, 8))
    positive = sum(min(gaps(order)) > 0 for order in permutations(headers))
    assert min(gaps(headers)) > 0 and 1 <= positive <= 5040 and size <= 90
    minimum_error_inverse = 4*2595*90**7
    assert Fraction(2**100, minimum_error_inverse) > 41_917_500_000
    print("header neighborhood, strictly losing orders, marginal gaps in units of 1/32:",
          size, positive, gaps(headers), flush=True)


def compare_old(copies):
    requests = connected_requests(copies)
    assert max(Counter(abs(lit) for row in requests for lit in row).values()) <= 4
    compiled = regularize_pair_requests(requests)
    old = compiled.rows
    assert len(old) == 2590*copies+5 and len({frozenset(map(abs, row)) for row in old}) == len(old)
    source = ConflictTreeSource(Counter(old))
    chart = compile_conflict_components(source)
    assert chart.deficits() == (0, 0)
    _, aligned_rows = source.aligned_system()
    scopes = {i: tuple(map(abs, row)) for i, row in aligned_rows.items()}
    assert nx.is_connected(nx.Graph((~i, v) for i, row in scopes.items() for v in row))
    assert max(Counter(v for row in scopes.values() for v in row).values()) <= 5
    coherent_deficit = matching_deficit(scopes)
    assert coherent_deficit >= 23*copies
    center, losses = source.conditional_word()
    assert all(not center[8*i+j] for i in range(copies) for j in range(1, 8))
    assert losses >= copies
    earlier = source.cost(source.split_word())
    majority = source.cost(majority_word(old))
    assert earlier >= copies and majority >= 6*copies and source.cost(source.conflict_model()) == 0
    occurrence = Counter(lit for row in old for lit in row)
    assert all(occurrence[-lit] >= 1 for lit in occurrence)
    assert len(old) == (len(center)-2*len(source.cells))*5
    print("copies, old rows, coherent deficit, conditional/earlier/majority losses, physical optimum:",
          copies, len(old), coherent_deficit, losses, earlier, majority, 0, flush=True)
    return old


def complete_bounds():
    denominator = 15*2595
    u = 2**48
    assert u//2 >= 100*denominator
    # (1-1/d)^d < 1/2 follows by the first two terms at (1+1/(d-1))^d.
    assert 1 + Fraction(denominator, denominator-1) > 2
    eps = Fraction(1, 2**40)
    transfer = 3*eps + 5*eps/(1-eps)
    mu = sum(Fraction(sum(comb(15, j)*3**(15-j) for j in range(i, 16)), 4**15)**2
             for i in range(1, 16))
    near = (1-eps)*(mu-Fraction(15, 2)*(Fraction(1, 2**25)+Fraction(1, 2**100))-915*transfer)
    assert near > Fraction(28171, 10000) > Fraction(45, 16)
    assert Fraction(u, 2595) > 41_917_500_000
    print("complete nearest lower, minimum dose for named losing centers:", float(near), u//2595, flush=True)


def preserve_selector_names(clauses, seed):
    frames, tests, colors, owners = triangle_inventory(clauses, seed, include_owners=True)
    names = sorted({abs(v) for frame in frames for v in frame})
    # After omitting the opposite copy, each padding site occurs in a single star.
    occurrences = Counter(abs(v) for frame in frames[::2] for v in frame)
    smallest = {}
    for owner, frame in zip(owners, frames[::2], strict=True):
        private = next(abs(v) for v in frame[30:] if occurrences[abs(v)] == 1)
        smallest[private] = owner
    ordered = sorted(names, key=lambda v: (0, smallest[v]) if v in smallest else (1, v))
    spelling = {name: i for i, name in enumerate(ordered, 1)}
    renamed = [tuple(spelling[abs(lit)] * (1 if lit > 0 else -1) for lit in frame) for frame in frames]
    print("support checks, index colors, signed triangle stars:", tests, colors, len(frames), flush=True)
    return renamed


def literal_comparison(old):
    rng = Random(43491)
    raw = ordinary_rows(tuple(enumerate(preserve_selector_names(old, 971))))
    sites = sorted({abs(v) for _, a, b in raw for v in (a, b)})
    flipped = {v for v in sites if rng.randrange(2)}
    raw = [(p, -a if abs(a) in flipped else a, -b if abs(b) in flipped else b) for p, a, b in raw]
    literal_names = sorted({abs(v) for row in old for v in row})
    index = {name: i for i, name in enumerate(literal_names, 1)}
    expected = Counter(tuple(sorted((index[abs(v)] * (1 if v > 0 else -1) for v in row), key=abs)) for row in old)
    for decorated in (False, True):
        _, _, blocks = print_native(raw, decorated)
        printed = [row[::-1] for block in blocks for row in block]
        del blocks
        rng.shuffle(printed)
        for reader in (conflict_triangle_words, split_triangle_words):
            result = reader(printed)
            assert result is not None and result.length == 1 and result.clauses == expected
            costs = tuple(literal_score(printed, word) for word in result.words)
            assert costs == result.costs == (result.old_loss, result.old_loss)
            assert (min(costs) == 0) == (reader == conflict_triangle_words)
            print("received clauses, reader, costs:", len(printed), reader.__name__, costs, flush=True)
            del result
        del printed


if __name__ == "__main__":
    ordered_margins()
    small = compare_old(1)
    for copies in (2, 4):
        compare_old(copies)
    complete_bounds()
    literal_comparison(small)
