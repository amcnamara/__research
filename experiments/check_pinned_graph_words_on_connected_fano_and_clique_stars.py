"""Read the graphic chart from high-width, signed balanced stars with repeated Fano planes."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_whole_star_interface_words_on_connected_strips import connected_sheets, literal_loss
from decoding_exterior_differences_from_three_shared_sites import difference_votes
from optimizing_whole_star_failures_on_linear_interfaces import ranks_and_suffix
from rounding_graphic_whole_star_comparisons_after_parity_pins import (
    GraphicStars, fano_point, native_graph_word, remove_fano_planes, rounded_cuts, standard_columns,
)
from graphic_row_syndromes_on_signed_pivot_clauses import graphic_edges
from signed_cut_decoding_when_original_rows_are_graphic import cut_errors, tree_signs
from small_components_of_the_balanced_exterior import ExteriorComponents


def padded_clique(q, rng, spacing, *, connect_blocks=False, macro_order=None):
    # The grid supplies distinct gluing sites at every finite clique size.
    base = [(2*x, 2*x+1) for x in range(30)]
    base.extend((2*x+y, 2*x+2+y) for x in range(29) for y in range(2))
    clique = list(range(59, 59+q))
    macros = base + list(combinations(clique, 2))
    if connect_blocks:
        macros.append((0, clique[1]))
    k = q//3
    noise = {(clique[i], clique[k+j]) for i in range(k) for j in range(k)
             if spacing and (k*i+j) % spacing == 0}
    # Each such edge has a separate triangle through clique[2k+(i+j) mod k].
    rng.shuffle(macros)
    if macro_order is not None:
        macro_order.extend(macros)
    edges = []
    vertex = 59 + q
    for u, v in macros:
        path = (u, vertex, vertex+1, v)
        vertex += 2
        edges.extend((a, b, j, j == 0 and (u, v) in noise)
                     for j, (a, b) in enumerate(zip(path, path[1:])))
    return connected_sheets(edges, vertex, range(59), rng)


def append_balanced_squares(rows, points, primary, direction, errors, anchor, labels,
                            planted, new_name, rng):
    """Complete opposite-bank primary pairs with attached signed squares."""
    marked = {a: [] for a in points}
    omitted = {a: [] for a in points}
    for a, b in zip(points, (*points[1:], points[0])):
        da, db = direction[a], direction[b]
        assert da != db
        for j in range(7):
            x = next(anchor)
            xa = new_name(labels[x] ^ da)
            xb = new_name(labels[x] ^ db)
            xab = new_name(labels[x] ^ da ^ db)
            omitted[a].append((x, xa))
            (omitted if j < 3 else marked)[a].append((xb, xab))
            marked[b].extend(((x, xb), (xa, xab)))
    for a in points:
        pivot = new_name()
        assert len(marked[a]) == 18 and len(omitted[a]) == 10
        pairs = primary[a] + marked[a] + omitted[a]
        for j, (u, v) in enumerate(pairs):
            assert labels[u] ^ labels[v] == direction[a]
            positive = j == 0 or 2 <= j < 11 or 20 <= j < 25
            left = rng.randrange(2)
            odd = int(not (a in errors and j == 1))
            signs = (int(not positive), left, int(not positive) ^ left ^ odd)
            triple = [(-z if sign ^ planted[z] else z)
                      for z, sign in zip((pivot, u, v), signs)]
            rng.shuffle(triple)
            rows.append(tuple(triple))


def fano_clique(q, seed, spacing=7):
    rng = Random(seed)
    rows, forced, labels, planted = padded_clique(q, rng, spacing)
    p = len(rows)//30
    t = q.bit_length()-1
    repetitions = (p+7*t-1)//(7*t)
    assert p <= 7*t*repetitions
    degree = Counter(abs(v) for row in rows for v in row)
    attach = [v for v in labels if degree[v] == 2]
    rng.shuffle(attach)
    needed = t*(1+49*repetitions)
    assert len(attach) >= needed
    anchor = iter(attach[:needed])
    next_name = max(planted)+1
    offset = max(label.bit_length() for label in labels.values())
    points = tuple(range(1, 8))
    directions = next(perm for perm in permutations(points) if all(
        (a & d).bit_count() % 2 == 0 for a, d in zip(points, perm)))
    direction = dict(zip(points, directions))

    def new_name(label=None):
        nonlocal next_name
        v = next_name
        next_name += 1
        planted[v] = rng.randrange(2)
        if label is not None:
            labels[v] = label
        return v

    for plane in range(t):
        shift = offset + 3*plane
        root = next(anchor)
        sites = {1: root}
        for j in points[1:]:
            sites[j] = new_name(labels[root] ^ ((1 ^ j) << shift))
        primary = {}
        for a in points:
            d = direction[a]
            primary[a] = [(sites[j], sites[j ^ d]) for j in points
                          if (a & j).bit_count() % 2 and j < (j ^ d)]
            assert len(primary[a]) == 2
        for _ in range(repetitions):
            append_balanced_squares(rows, points, primary, {a: d << shift for a,d in direction.items()},
                                    (), anchor, labels, planted, new_name, rng)
    assert len(set(labels.values())) == len(labels)
    assert literal_loss(rows, planted) == 0
    return rows, forced, t, repetitions, p


def algebra_controls():
    count = 0
    for pin in (1, 2, 4):
        for rhs in range(128):
            desired = [(rhs >> i) & 1 for i in range(7)]
            columns = tuple(range(1, 8))
            loss = lambda bits: sum(((bits & a).bit_count() % 2) != b
                                    for a, b in zip(columns, desired))
            target = min(map(loss, range(8)))
            found = min(sum((((x & (a & ~pin)).bit_count() % 2) ^ (z if a & pin else 0)) != b
                            for a, b in zip(columns, desired)) for x in range(8) for z in (0, 1))
            assert target == found
            count += 1
    for dims in range(1, 8):
        planes = [a << (3*i) for i in range(dims) for a in range(1, 8)]
        assert remove_fano_planes(planes, dims-1) is None
        residual, tags, pins = remove_fano_planes(planes, dims)
        assert len(pins) == dims and fano_point(residual) is None
        for a, tag, row in zip(residual, tags, planes):
            for j, pin in enumerate(pins):
                if tag & (1 << j):
                    a ^= pin
            assert a == row
    # One mixed pin with nonzero projection in both independent planes
    # preserves each Fano restriction even if one column elsewhere is deleted.
    mixed = 0
    columns = tuple(range(1, 8)) + tuple(i << 3 for i in range(1, 8))
    for a, b in product(range(1, 8), repeat=2):
        pin = a ^ (b << 3)
        lead = 1 << (pin.bit_length()-1)
        reduced = [c ^ (pin if c & lead else 0) for c in columns]
        for e in range(len(columns)):
            assert fano_point(reduced[:e]+reduced[e+1:]) is not None
            mixed += 1
    # At the exact tolerance used by the constructor, a single bad
    # forest sign reverses 65536 edges until the rational Gram repair.
    graph = [(0, 1)]*65537
    targets = [0] + [1]*65536
    start = tree_signs(graph, targets)
    eps = Fraction(1, 1 << 20)
    assert len(cut_errors(graph, targets, start)) == 65536
    first = next(rounded_cuts(graph, targets, start, 19*eps, eps))
    assert len(cut_errors(graph, targets, first)) == 1
    assert 19*(eps + Fraction(3,2048) + Fraction(3,2048)) < Fraction(1,16)
    assert 2*eps < Fraction(3,2048)**2
    return count, mixed, len(graph)

def word_controls():
    cases = []
    natives = 0
    for q in (6, 8, 11, 16):
        rows, forced, t, repeats, p = fano_clique(q, 3522 + q)
        assert len(ExteriorComponents(rows).sites) == 1
        decoder = GraphicStars(rows)
        assert decoder.edges is not None and len(decoder.pins) == t
        assert all(len(b) == 1 for b in decoder.stars.reduced)
        assert 16*repeats*t > len(decoder.stars.groups)
        assert GraphicStars(rows, pin_cap=t-1).edges is None
        assert not difference_votes(decoder.stars.groups)[1]
        result = decoder.solve()
        assert forced <= result.bad and 16*result.bad < len(decoder.stars.groups)
        assert literal_loss(rows, result.word) == result.cost and 32*result.cost < 3*len(rows)
        width = max(ranks_and_suffix(decoder.stars.reduced)[0])
        cases.append((q, t, repeats, p, width, forced, result.bad, result.cost))
        if q == 6:
            col, rank = standard_columns(decoder.columns)
            assert graphic_edges(col, rank) is None
            rng = Random(83505)
            for decorated in (False, True):
                _, last, blocks = print_native(rows, decorated)
                flips = [rng.randrange(2) for _ in range(last+1)]
                printed = []
                for block in blocks:
                    for clause in block:
                        row = [-v if flips[abs(v)] else v for v in clause]
                        rng.shuffle(row)
                        printed.append(tuple(row))
                rng.shuffle(printed)
                physical = native_graph_word(printed)
                assert len(physical.pins) == t and forced <= physical.bad
                assert 16*physical.bad < len(decoder.stars.groups)
                assert set(physical.word) == {abs(v) for clause in printed for v in clause}
                assert literal_loss(printed, physical.word) == physical.cost
                assert 32*physical.cost < 3*len(rows)
                natives += len(printed)
    return cases, natives


if __name__ == "__main__":
    print("Fano minima, mixed-pin deletions, rounded parallel edges", algebra_controls(), flush=True)
    print("Clique, pins, repetitions, main pivots, width, forced, found, loss; native clauses",
          word_controls())
