"""Literal equal-count path recognition, eight-cycle counts, and incompatible signed tilings."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_paired_winding_at_native_junctions import BAD, integer_h, minimum_word, ratio_floor, signature
from check_sat_loss_at_five_row_junctions import print_native
from paired_winding_at_native_junctions import as_index
from three_junction_winding_on_five_external_bits import (
    ThreeJunctionWinding, paths_by_signed_fields, pinned_product_rows, printed_path,
    three_path_torus, torus_path_layout, torus_paths_by_eight_cycles, windable_up_to_five,
)
from winding_at_signed_five_row_junctions import BITS, TRIPLES, signed_groups, thermal_table


def path_set(pairs):
    return {frozenset(pair) for pair in pairs}


def histogram(rows, word):
    return Counter(sum(word[abs(lit)] ^ (lit < 0) for lit in row) for row in rows)


def signed_port_controls():
    checks = 0
    for far in BITS:
        g = 1 if far else 9
        rows = printed_path((1, 2, 3, 4, 5), (6, 7), far, relocated=True)
        groups = signed_groups(rows)
        assert len(groups) == 3 and all(sum(h.values()) == 99 for h in groups.values())
        for scope, h in groups.items():
            for switch in TRIPLES:
                for order in permutations(range(3)):
                    actual = Counter()
                    for bits, count in h.items():
                        actual[tuple(bits[j] ^ switch[j] for j in order)] += count
                    scores = [abs(sum((2*z[j]-1)*a for z, a in actual.items())) for j in range(3)]
                    desired = [g * (3 if v > 5 else 1) for v in scope] if 3 in scope else [
                        g * (7 if v > 5 else 1) for v in scope]
                    assert scores == [desired[j] for j in order]
                    checks += 1
    return checks


def word_and_pin_controls(rng):
    equality = terms = partitions = draws = pin_tests = native_rows = 0
    for far in BITS:
        regular = printed_path((1, 2, 3, 4, 5), (6, 7), far)
        rows = printed_path((1, 2, 3, 4, 5), (6, 7), far, relocated=True)
        switches = {1, 4, 7}
        scrambled = [tuple(-v if abs(v) in switches else v for v in rng.sample(row, 3))
                     for row in rng.sample(rows, len(rows))]
        hist = {}
        for bits in product(BITS, repeat=7):
            word = dict(enumerate(bits, 1))
            expected = histogram(regular, {v: b ^ (v in switches) for v, b in word.items()})
            hist[bits] = histogram(scrambled, word)
            assert expected == hist[bits]
            equality += 1
        assert min(h[0] for h in hist.values()) == 33 * far
        witness = {v: int(v in switches) for v in range(1, 8)}
        assert direct_loss(scrambled, witness) == 33 * far
        for dec in BITS:
            h = integer_h(dec)
            physical_scale = (thermal_table(dec)[0] / h[0])**len(rows) * (1 << (len(rows)+1))
            raw = {x: prod(h[j]**m for j, m in counts.items()) for x, counts in hist.items()}
            native_rows += minimum_word(scrambled, witness, dec)
            for pu, pv in product((None, 0, 1), repeat=2):
                pins = {j: bit for j, bit in ((6, pu), (7, pv)) if bit is not None}
                law = ThreeJunctionWinding(scrambled, dec, pins=pins)
                tile, = law.paths
                assert set(tile.internal) == {6, 7}
                ratio = None
                for outer in product(BITS, repeat=5):
                    word = dict(zip(tile.boundary, outer))
                    for inner in product(BITS, repeat=2):
                        word.update(zip(tile.internal, inner))
                        value = tile.terms[as_index(outer)][as_index(inner)]
                        if any(word[j] != b for j, b in pins.items()):
                            assert value == 0
                        else:
                            actual = raw[tuple(word[j] for j in range(1, 8))]
                            if ratio is None:
                                ratio = Fraction(value, actual)
                            assert value * ratio.denominator == actual * ratio.numerator
                        terms += 1
                # Check every partial exterior pin using the actual joined table.
                for evidence in product((None, 0, 1), repeat=5):
                    restricted = tuple(int(val) for bits, val in tile.table.items()
                                       if all(p is None or p == bit for bit, p in zip(bits, evidence)))
                    assert windable_up_to_five(restricted)
                    pin_tests += 1
                pins[2] = 1
                sampled = ThreeJunctionWinding(scrambled, dec, pins=pins)
                expected = physical_scale * sum(w for x, w in raw.items()
                                                if all(x[j-1] == b for j, b in pins.items()))
                assert sampled.relative_partition(Fraction(1, 8), Fraction(1, 20), rng) == expected
                partitions += 1
                full = sampled.sample_exact(rng)
                _, last, blocks = print_native(scrambled, dec)
                assert set(full) == set(range(1, last+1)) and all(full[j] == b for j, b in pins.items())
                assert sum(direct_loss(block, full) for block in blocks) >= direct_loss(scrambled, full)
                draws += 1
    return equality, terms, pin_tests, partitions, draws, native_rows


def graph_profile(side, root):
    """Direct simple walks through length eight in torus coordinates, without signs."""
    def neighbors(pos):
        i, j, role = pos
        if role == 0:
            return ((i, j, 1), ((i-1) % side, j, 2), (i, (j-1) % side, 2))
        if role == 1:
            return ((i, j, 0), (i, j, 2), ((i+side//2) % side, j, 1))
        return ((i, j, 1), ((i+1) % side, j, 0), (i, (j+1) % side, 0))

    walks = [(root,)]
    result = Counter()
    for _ in range(8):
        next_walks = []
        for path in walks:
            for other in neighbors(path[-1]):
                if other == root and len(path) >= 3:
                    result[len(path)] += 1
                elif other not in path:
                    next_walks.append(path + (other,))
        walks = next_walks
    return {k: v//2 for k, v in result.items()}


def path_with_reassigned_left(layout, p, q):
    boundary, (u, v) = layout[p]
    if q == p:
        return boundary, (u, v)
    left_at_q, (uq, _) = layout[q]
    edge, = set(boundary[3:]) & set(left_at_q[:2])
    other_right, = set(boundary[3:]) - {edge}
    other_left, = set(left_at_q[:2]) - {edge}
    return (u, boundary[2], other_right, other_left, uq), (v, edge)


def ambiguous_layout(side, choices):
    """Independent hexagon matchings on exactly the original unlabelled torus graph."""
    if side % 6:
        raise ValueError("the ambiguous construction uses sides divisible by six")
    layout = list(torus_path_layout(side))
    anchors = [(i, j) for i, j in product(range(side), repeat=2) if (i-j) % 3 == 0]
    if len(choices) != len(anchors):
        raise ValueError("one choice per disjoint hexagon is required")

    def pos(i, j):
        return (i % side) * side + j % side

    for (i, j), choice in zip(anchors, choices):
        base, east, north, diag = pos(i, j), pos(i+1, j), pos(i, j+1), pos(i+1, j+1)
        assigned = (north, east, diag) if choice else (east, diag, north)
        for p, q in zip((base, east, north), assigned):
            yield path_with_reassigned_left(layout, p, q)


def sheared_torus_controls(side):
    layout = list(torus_path_layout(side))

    def pos(i, j):
        return (i % side) * side + j % side

    sheared = [path_with_reassigned_left(layout, pos(i,j), pos(i+1,j))
               for i, j in product(range(side), repeat=2)]
    assert path_set(p for _, p in layout).isdisjoint(path_set(p for _, p in sheared))
    ports = {}
    for p, (boundary, _) in enumerate(sheared):
        for v in boundary:
            ports.setdefault(v, []).append(p)
    actual = {frozenset(ends) for ends in ports.values()}
    wanted = {frozenset((pos(i,j), pos(i+di,j+dj))) for i, j in product(range(side), repeat=2)
              for di, dj in ((1,0), (-1,1), (side//2,0))}
    assert actual == wanted and len(actual) == 5*side**2//2
    return len(actual)


def complete_bipartite_control(rng):
    # The two shores are 0,1,2 and 3,4,5. Every induced path has at most three vertices.
    sides = [set(range(3)), set(range(3, 6))]
    vertices = set.union(*sides)
    edges = {(i, j): 1 + 3*i + j-3 for i, j in product(*sides)}
    scopes = {i: {v for edge, v in edges.items() if i in edge} for i in vertices}
    paths = set()
    for k in range(1, 7):
        for block in combinations(sorted(vertices), k):
            inside = [edge for edge in edges if set(edge) <= set(block)]
            degrees = Counter(i for edge in inside for i in edge)
            if len(inside) == k-1 and all(degrees[i] <= 2 for i in block):
                paths.add(frozenset(block))
    assert max(map(len, paths)) == 3
    covers = (((0, 3, 1), (4, 2, 5)), ((1, 4, 2), (5, 0, 3)))
    valid = [{frozenset(tile) for tile in cover} for cover in covers]
    assert valid[0].isdisjoint(valid[1])

    def partitions(left):
        if not left:
            yield set()
            return
        for block in paths:
            if min(left) in block and block <= left:
                for rest in partitions(left - block):
                    yield rest | {block}

    checked = 0
    for partition in partitions(vertices):
        assert any(partition - good for good in valid)
        checked += 1
    draws = 0
    for cover, far, dec in product(covers, BITS, BITS):
        rows, marked = [], []
        for left, middle, right in cover:
            u, = scopes[left] & scopes[middle]
            v, = scopes[right] & scopes[middle]
            c, = scopes[middle] - {u, v}
            boundary = (*sorted(scopes[left] - {u}), c, *sorted(scopes[right] - {v}))
            rows.extend(printed_path(boundary, (u, v), far, relocated=True))
            marked.append((u, v))
        law = ThreeJunctionWinding(rows, dec)
        assert path_set(p.internal for p in law.paths) == path_set(marked)
        full = law.sample_exact(rng)
        assert (32*direct_loss(rows, full) < 3*len(rows)) == (not far)
        draws += 1
    return len(paths), checked, draws


def graph_and_tiling_controls(rng):
    profiles = 0
    for side in range(6, 21, 2):
        for role, cycles in enumerate((5, 6, 5)):
            assert graph_profile(side, (0, 0, role)) == {8: cycles}
            profiles += 1
    side = 6
    volume = side**2
    canonical, internal = three_path_torus(side, True, relocated=True)
    scopes = signed_groups(canonical)
    assert path_set(torus_paths_by_eight_cycles(scopes)) == path_set(internal)
    choices = tuple(product(BITS, repeat=volume//3))
    reference = path_set(p for _, p in ambiguous_layout(side, choices[0]))
    complement = path_set(p for _, p in ambiguous_layout(side, choices[-1]))
    assert reference.isdisjoint(complement)
    for mask in choices:
        tiling = path_set(p for _, p in ambiguous_layout(side, mask))
        assert len(tiling) == volume
        assert len(tiling & reference) == volume - 3*sum(mask)
        assert len(tiling & complement) == 3*sum(mask)
    literal_rows = 0
    for far, mask in product(BITS, (choices[0], choices[1026], choices[-1])):
        layout = list(ambiguous_layout(side, mask))
        rows = [r for outside, inside in layout for r in printed_path(outside, inside, far, relocated=True)]
        switch = {v for v in sorted({v for s in scopes for v in s}) if rng.randrange(2)}
        switched = [tuple(-v if abs(v) in switch else v for v in rng.sample(r, 3))
                    for r in rng.sample(rows, len(rows))]
        groups = signed_groups(switched)
        assert groups.keys() == scopes.keys() and all(sum(v.values()) == 99 for v in groups.values())
        assert path_set(paths_by_signed_fields(groups)) == path_set(p for _, p in layout)
        gauge = {v: int(v in switch) for scope in scopes for v in scope}
        assert direct_loss(switched, gauge) == 33 * volume * far
        literal_rows += len(rows)
    # The production entry takes only switched, shuffled rows and pins.
    # Leave one exterior free and pin one internal bit to its other value.
    inside = {v for _, pair in layout for v in pair}
    pins = {v: b for v, b in gauge.items() if v not in inside}
    del pins[min(pins)]
    pins[min(inside)] = 1 - gauge[min(inside)]
    law = ThreeJunctionWinding(switched, pins=pins)
    full = law.sample_exact(rng)
    assert all(full[v] == b for v, b in pins.items()) and direct_loss(switched, full) >= 33 * volume
    return profiles, len(choices), literal_rows, len(full)


def incorrect_path_deficits():
    results = []
    for dec, g in product(BITS, (1, 9)):
        h = integer_h(dec)
        rho = Fraction(h[0]*h[1], h[2]*h[3])
        native = signature(BAD, h)
        f = tuple(native[(1 << j)-1]**g for j in range(4))
        gaps = []
        for k, l in ((0, 0), (3, 0), (3, 3)):
            left = (rho.denominator**(k*g), rho.numerator**(k*g))
            right = (rho.denominator**(l*g), rho.numerator**(l*g))
            w = tuple(sum(left[u]*right[v]*f[a+b+u]*f[u+c+v]*f[v+d+e]
                          for u, v in product(BITS, repeat=2))
                      for a, b, c, d, e in product(BITS, repeat=5))
            deficits = [2*max(row)-sum(row) for mask, indices in pinned_product_rows()
                        for row in [[w[x]*w[x^mask] for x in indices]]]
            if l == 0:
                assert max(deficits) > 0
                mask, indices = (13, (0, 1, 4, 5)) if k == 0 else (7, (24, 25, 26, 27))
                witness = [w[x]*w[x^mask] for x in indices]
                assert 2*max(witness)-sum(witness) == max(deficits)
                gaps.append(ratio_floor(max(deficits), sum(w)**2))
            else:
                assert max(deficits) < 0 and windable_up_to_five(w)
        results.append((dec, g, tuple(gaps)))
    assert [r[2] for r in results] == [(-20, -9), (-146, -61), (-21, -10), (-141, -64)]
    return results


if __name__ == "__main__":
    rng = Random(80851)
    print("local switched and permuted port profiles", signed_port_controls(), flush=True)
    print("literal histograms, hidden terms, all pins, exact counts, draws, lifted rows",
          word_and_pin_controls(rng), flush=True)
    print("cycle profiles, distinct tilings, shuffled signed rows, full torus draw names",
          graph_and_tiling_controls(rng), flush=True)
    print("coarse edges on the two incompatible port-permuted tori",
          [sheared_torus_controls(s) for s in (6, 8, 12, 18)], flush=True)
    print("induced path blocks of all sizes, full partitions, native bipartite draws",
          complete_bipartite_control(rng), flush=True)
    print("five-bit proper-test deficit log floors with zero and one marked edge",
          incorrect_path_deficits(), flush=True)
