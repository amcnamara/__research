"""Score complete reconstructed words and constrained completions on many-site exteriors."""

from collections import Counter
from itertools import combinations, product
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word, loss
from projecting_signed_pivots_onto_a_shore_of_the_exterior import (
    ExteriorComponents, ShoreProjection, covering_code, native_shore_word,
)


PIVOT_SIGNS = ((-1, -1, 1, 1), (-1, -1, 1, 1), (1, -1, 1, -1), (1, -1, 1, -1))


def right_sign(i, j):
    character = -1 if (i & j).bit_count() % 2 else 1
    return PIVOT_SIGNS[i][j] * character


def four_by_four():
    assert all(sum(row) == 0 for row in PIVOT_SIGNS)
    assert all(sum(right_sign(i, j) for i in range(4)) == 0 for j in range(4))
    histogram = Counter()
    for values in product((0, 1), repeat=8):
        score = sum(values[i] == (PIVOT_SIGNS[i][j] < 0) and values[4+j] == (right_sign(i, j) < 0)
                    for i, j in product(range(4), repeat=2))
        histogram[score] += 1
    assert min(histogram) == 2 and sum(histogram.values()) == 256
    return histogram


def four_by_four_stars(q):
    """Thirty components; a four-pivot group uses seven Walsh blocks and two further rows."""
    if q < 4 or q % 2:
        raise ValueError("the smaller shore must have even size at least four")
    groups = 2*q
    rows, fixed = [], {}
    for group, i in product(range(groups), range(4)):
        p = 4*group+i+1
        fixed[p] = int(i == 3)
        for column in range(30):
            if column < 28:
                signs = tuple(row[column % 4] for row in PIVOT_SIGNS)
                right = right_sign(i, column % 4)
            else:
                signs = ((1,) if column == 28 else (-1,))*4
                right = 1
            same = [k for k in range(4) if signs[k] == signs[i]]
            shore = q if len(same) == 4 else q//2
            start = q//2 if len(same) == 2 and signs[i] < 0 else 0
            offset = start + (group+same.index(i)) % shore
            first = 4*groups + 3*q*column + 1
            u, v = first+offset, first+q+group
            rows.append((signs[i]*p, u, right*v))
            fixed[u] = 0
            fixed[v] = int(column >= 28 or column % 4 != 3)
    return rows, fixed


def affine_signing(rng):
    """Each exterior is the edge subdivision of K5; the ordinary contacts lie on affine lines."""
    prime, width = 31, 30
    pairs = list(combinations(range(5), 2))
    edges = [(i, e) for e, pair in enumerate(pairs) for i in pair]
    pivot_count = prime*len(edges)
    placement = [rng.sample(edges, len(edges)) for _ in range(width*prime)]
    plant = [rng.randrange(2) for _ in range(width*prime*5)]
    rows = []
    for slope, intercept in product(range(len(edges)), range(prime)):
        p = slope*prime + intercept + 1
        h = rng.randrange(2)
        for column in range(width):
            component = column*prime + (slope*column+intercept) % prime
            i, e = placement[component][slope]
            first = pivot_count + 15*component + 1
            u, v = first+i, first+5+e
            sign = int(column >= width//2)
            tested = 1 ^ h ^ sign ^ plant[5*component+i]
            rows.append(((-1)**sign*p, (-1)**tested*u, (-1)**rng.randrange(2)*v))
    return rows


def check_covers():
    checked = 0
    for length in range(1, 9):
        for radius in range(length+1):
            code = covering_code(length, radius)
            full = (1 << length)-1
            assert all((x ^ full) in code for x in code)
            for x in range(1 << length):
                assert min((x ^ y).bit_count() for y in code) <= radius
                checked += 1
    return checked


def check_affine(rng):
    rows = affine_signing(rng)
    problem = ShoreProjection(ExteriorComponents(rows))
    assert nx.is_connected(problem.comparisons)
    assert len(problem.tested) == 930 and {len(v) for v in problem.tested.values()} == {5}
    occurrences = Counter(tuple(sorted(map(abs, pair))) for row in rows for pair in combinations(row, 2))
    assert max(occurrences.values()) == 1
    graph = problem.model.interaction
    distinct = Counter(pair for p in problem.model.pivots for pair in combinations(sorted(graph[p]), 2))
    assert max(distinct.values()) == 1
    perfect = problem.solution()
    assert perfect is not None and loss(rows, perfect) == 0
    code = covering_code(5, 1)
    score, raw = problem.covered_word(dict.fromkeys(problem.tested, code))
    assert score == loss(rows, raw) <= len(rows)//20
    broken = list(rows)
    p, u, v = broken[0]
    broken[0] = p, -u, v
    assert ShoreProjection(ExteriorComponents(broken)).solution() is None
    print(f"{len(rows):,} affine rows, {len(distinct):,} single contact pairs, covering-code score {score}")


def check_walsh_native(rng):
    q = 48
    rows, fixed = four_by_four_stars(q)
    groups = 2*q
    problem = ShoreProjection(ExteriorComponents(rows))
    assert len(problem.tested) == 30 and {len(v) for v in problem.tested.values()} == {q}
    assert {len(v) for v in problem.model.sites.values()} == {3*q}
    assert set(v for sites in problem.tested.values() for v in sites) == {
        v for v, d in problem.comparisons.degree if d == 8
    }
    assert loss(rows, fixed) == 14*groups and loss(rows, problem.solution()) == 0
    restricted_floor = 14*groups - 8*len(problem.tested)
    assert 32*restricted_floor > 3*len(rows)
    native = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        received, names = transformed([row for block in blocks for row in block], rng)
        del blocks
        perfect = native_shore_word(received)
        assert perfect is not None and loss(received, perfect) == 0
        canonical = lift_named_word(rows, fixed, decorated)
        bad = {abs(names[v]): value ^ (names[v] < 0) for v, value in canonical.items()}
        actual = loss(received, bad)
        assert actual == 14*groups
        native.append((len(received), actual))
    print(f"{len(rows):,} old rows; fixed shore optimum {14*groups}, three-list floor {restricted_floor}, "
          f"strict cutoff {3*len(rows)//32}; complete prints (rows, fixed score) {native}, both perfect scores zero")


if __name__ == "__main__":
    print(f"256 Walsh boundaries {dict(sorted(four_by_four().items()))}; {check_covers():,} codeword distances")
    check_affine(Random(287003))
    check_walsh_native(Random(312097))
