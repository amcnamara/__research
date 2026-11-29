"""Literal, graphic and exhaustive controls for the whole-star block-loss trellis."""

from collections import Counter
from itertools import product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from decoding_exterior_differences_from_three_shared_sites import difference_votes
from optimizing_whole_star_failures_on_linear_interfaces import (
    StarInterface, count_bad, minimum_bad_blocks, native_interface_word, ranks_and_suffix,
)
from small_components_of_the_balanced_exterior import ExteriorComponents


def literal_loss(rows, word):
    return sum(not any(word[abs(v)] ^ (v < 0) for v in row) for row in rows)


def affine_checks():
    rng = Random(98621)
    words = cases = 0
    for n in range(1, 9):
        for _ in range(80):
            blocks = [[(rng.randrange(1 << n), rng.randrange(2)) for _ in range(rng.randrange(7))]
                      for _ in range(rng.randrange(10))]
            result = minimum_bad_blocks(blocks)
            assert result.bad == min(count_bad(blocks, x) for x in range(1 << n))
            assert count_bad(blocks, result.exterior) == result.bad
            cap = max(result.widths) - 1
            assert minimum_bad_blocks(blocks, cap).bad is None
            words += 1 << n
            cases += 1
    blocks = [[(1, 0), (2, 0), (4, 0), (8, 0)], [(1, 1), (3, 0)], [(4, 1), (12, 0)]]
    optimum = minimum_bad_blocks(blocks)
    assert (optimum.exterior, optimum.bad, optimum.widths) == (15, 1, (0, 4, 2, 0))
    losses = [sum((a & x).bit_count() % 2 != b for group in blocks for a, b in group)
              for x in range(16)]
    assert losses[15] == 4 and min(losses) == 2
    assert all(count_bad(blocks, x) == 2 for x, loss in enumerate(losses) if loss == 2)
    return cases + 1, words + 16


def strip(h, length, seed, spacing=3):
    """Return signed rows and independent planted/coordinate controls; the search gets only rows."""
    if min(h, length) < 2 or h * length < 58 or spacing < 3:
        raise ValueError("two grid directions, 58 distinct grid vertices and spacing >= 3 required")
    rng = Random(seed)
    base = list(product(range(length), range(h)))
    index = {v: i for i, v in enumerate(base)}
    vertex_count = len(base)
    edges = []
    for x in range(length):
        # Verticals in each column first, then horizontals from that column.
        macros = [((x, j), (x, j+1), False) for j in range(h-1)]
        if x + 1 < length:
            macros += [((x, j), (x+1, j), x % spacing == 0 and j % 2 == 1)
                       for j in range(h)]
        for start, end, noisy in macros:
            path = (index[start], vertex_count, vertex_count + 1, index[end])
            vertex_count += 2
            edges.extend((u, v, pos, noisy and pos == 0)
                         for pos, (u, v) in enumerate(zip(path, path[1:])))
    rows, noisy_count, _, _ = connected_sheets(edges, vertex_count, range(h*length), rng)
    return rows, noisy_count, vertex_count


def connected_sheets(edges, vertex_count, gluing_sites, rng):
    """Make the literal thirty-sheet formula for a triply subdivided bridgeless base."""
    label = [1 << (30 + i) for i in range(vertex_count)]
    sites = [[30 * i + j for j in range(30)] for i in range(vertex_count)]
    originals = list(gluing_sites)
    rng.shuffle(originals)
    chain = (0, *range(2, 30), 1)
    for i, (j, k) in enumerate(zip(chain, chain[1:])):
        a, b = originals[2*i:2*i+2]
        sites[b][k], sites[b][j] = sites[a][j], sites[a][k]
        label[b] = label[a] ^ (1 << j) ^ (1 << k)
    colors = {}
    for i in range(vertex_count):
        for j, name in enumerate(sites[i]):
            color = label[i] ^ (1 << j)
            assert colors.setdefault(name, color) == color
    assert len(set(colors.values())) == len(colors)

    old = sorted(colors)
    rng.shuffle(old)
    exterior = {v: i+1 for i, v in enumerate(old)}
    pivot_ids = list(range(len(old)+1, len(old)+len(edges)+1))
    rng.shuffle(pivot_ids)
    planted = {v: rng.randrange(2) for v in (*exterior.values(), *pivot_ids)}
    omission = [list(range(2, 12)), list(range(12, 21)) + [2], list(range(21, 30)) + [12]]
    rows = []
    noisy_count = 0
    for p, (u, v, segment, noisy) in zip(pivot_ids, edges):
        skip = omission[segment]
        retained = [j for j in range(2, 30) if j not in skip]
        bank = {0, *retained[:9], *skip[:5]}
        for j in [0, 1, *retained, *skip]:
            a, b = sites[u][j], sites[v][j]
            assert colors[a] ^ colors[b] == label[u] ^ label[v]
            sign_p = int(j not in bank)
            sign_a = rng.randrange(2)
            parity = int(not (noisy and j == 1))
            sign_b = sign_p ^ sign_a ^ parity
            variables = (p, exterior[a], exterior[b])
            row = [(-v if (sign ^ planted[v]) else v)
                   for v, sign in zip(variables, (sign_p, sign_a, sign_b))]
            rng.shuffle(row)
            rows.append(tuple(row))
        noisy_count += noisy
    assert literal_loss(rows, planted) == 0
    return rows, noisy_count, {exterior[v]: label for v, label in colors.items()}, planted


def graphic_checks():
    tested = []
    native_count = 0
    for height, length in ((2, 30), (3, 20), (4, 16), (5, 12), (6, 10)):
        rows, bad, vertex_count = strip(height, length, 3185 + height)
        model = StarInterface(rows)
        p = len(model.groups)
        assert len(ExteriorComponents(rows).sites) == 1
        degrees = Counter(abs(v) for _, a, b in model.rows for v in (a, b))
        assert min(degrees.values()) == 2 and max(degrees.values()) <= 8
        assert len(model.bridges) == 18 * p
        assert all(len(block) == 19 for block in model.original)
        assert all(len(block) == 1 for block in model.reduced)
        result, word, loss = model.solve()
        widths, suffix, _ = ranks_and_suffix(model.original)
        assert widths == result.widths and len(suffix) == 18*p + vertex_count - 1
        assert height - 1 <= max(widths) <= 2*height+1
        assert result.bad == bad and 0 < 16 * bad < p
        # Rebuild each disjoint 12-address contradiction in the actual
        # selected alternating paths, including the received signed offsets.
        offset = 0
        macros = {}
        for x in range(length):
            for y in range(height-1):
                macros[(x, y, "up")] = range(offset, offset + 3)
                offset += 3
            if x + 1 < length:
                for y in range(height):
                    macros[(x, y, "right")] = range(offset, offset + 3)
                    offset += 3
        used = set()
        for x in range(0, length-1, 3):
            for y in range(0, height-1, 2):
                cycle = [i for label in ((x, y, "up"), (x+1, y, "up"),
                                         (x, y, "right"), (x, y+1, "right"))
                         for i in macros[label]]
                assert len(set(cycle)) == 12 and used.isdisjoint(cycle)
                used.update(cycle)
                mask = rhs = 0
                for i in cycle:
                    a, b = model.original[i][0]
                    mask ^= a
                    rhs ^= b
                assert (mask, rhs) == (0, 1)
        assert len(used) == 12 * bad
        assert literal_loss(rows, word) == loss and 32 * loss < 3 * len(rows)
        assert not difference_votes(model.groups)[1]
        assert model.solve(max(widths)-1)[1] is None
        if height == 2:
            # Keep the path numbers carrying row order. Gauge every native name,
            # then discard clause storage order and literal positions.
            rng = Random(6371)
            for decorated in (False, True):
                _, last, blocks = print_native(rows, decorated)
                gauge = [rng.randrange(2) for _ in range(last+1)]
                native = []
                for block in blocks:
                    for clause in block:
                        translated = [-v if gauge[abs(v)] else v for v in clause]
                        rng.shuffle(translated)
                        native.append(tuple(translated))
                rng.shuffle(native)
                measured, actual_word, price = native_interface_word(native)
                assert measured.bad == bad and measured.widths == widths
                assert set(actual_word) == {abs(v) for clause in native for v in clause}
                assert literal_loss(native, actual_word) == price and 32 * price < 3 * len(rows)
                native_count += len(native)
        tested.append((height, length, p, max(widths), bad, loss))
    return tested, native_count


def bridge_controls():
    # A second set of literal controls shares a few exterior names across
    # two stars and includes parallel marked edges; enumerate the reduced
    # variables exhaustively and compare the uncompressed exact optimum.
    rng = Random(7984)
    tests = 0
    for common in range(2, 9):
        for _ in range(4):
            rows = []
            for pivot in (1, 2):
                for j in range(30):
                    a = 10 + 2*j
                    b = a + 1
                    if pivot == 2 and j >= common:
                        a += 100
                        b += 100
                    s = 1 if j % 2 == 0 else -1
                    rows.append((s*pivot, rng.choice((-a, a)), rng.choice((-b, b))))
            model = StarInterface(rows)
            reduced, _, _ = model.solve(width_cap=8)
            original = minimum_bad_blocks(model.original)
            assert reduced.bad == original.bad and reduced.widths == original.widths
            assert len(model.bridges) == 2*(20-common)
            # Contract each shared exterior pair to its single parity.
            parities = [(model.names.index(10+2*j), j) for j in range(common)]
            best = min(count_bad(model.reduced, sum(((x >> j) & 1) << site for site, j in parities))
                       for x in range(1 << common))
            assert best == original.bad
            tests += 1
    return tests


if __name__ == "__main__":
    print("Exhaustive affine cases and words", affine_checks(), flush=True)
    print("Parallel-edge bridge controls", bridge_controls(), flush=True)
    print("Signed strips (h,L,pivots,width,bad,ordinary loss), native rows", graphic_checks())
