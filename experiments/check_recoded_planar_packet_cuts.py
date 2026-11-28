"""Finite controls for planar character cuts, affine pins and a gap-preserving XOR chain."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

import networkx as nx

from affine_orbit_tests_for_native_pair_merges import apply_columns, coordinate_solver, echelon, insert
from check_affine_xor_path_evidence import direct_loss
from compressing_native_right_extension_messages import reduce_equations
from semilinear_shift_grouping import xor_clauses
from signed_pair_summaries_on_affine_sat import clauses_for
from trellis_for_affine_path_evidence import profile
from uniform_xor_packet_failures import finite_scopes


def rank(rows):
    return len(echelon(rows))


def projected_with_one_pin(rows, pin):
    # Representatives with the pin's leading bit cleared form a quotient basis.
    leading = 1 << (pin.bit_length() - 1)
    return [row ^ pin if row & leading else row for row in rows]


def pin_controls():
    # Two six-row circuits on disjoint coordinates, so any five rows are independent.
    rows = [1 << j for j in range(5)] + [31]
    rows += [row << 5 for row in rows]
    assert all(rank(block) == 5 for block in combinations(rows, 5))
    worst = 0
    for pin in range(1, 1024):
        counts = Counter(projected_with_one_pin(rows, pin))
        spoiled = sum(count for image, count in counts.items() if not image or count > 1)
        worst = max(worst, spoiled)
        assert spoiled <= 2
    assert worst == 2
    return 1023, worst


def planar_part(words):
    graph = nx.Graph()
    kept, rest = [], []
    for word in words:
        sites = [j + 1 for j in range(word.bit_length()) if word >> j & 1]
        if len(sites) == 1:
            sites.insert(0, 0)
        if len(sites) == 2:
            graph.add_edge(*sites)
            if nx.check_planarity(graph)[0]:
                kept.append(word)
                continue
            graph.remove_edge(*sites)
        rest.append(word)
    assert len(kept) <= 3 * rank(kept)
    return kept, rest


def tree_width(tree, leaves):
    full = set(range(len(leaves)))
    full_rank = rank(row for block in leaves for row in block)
    widths = []

    def visit(node):
        if isinstance(node, int):
            group = {node}
        else:
            group = visit(node[0]) | visit(node[1])
        left = rank(row for i in group for row in leaves[i])
        right = rank(row for i in full - group for row in leaves[i])
        widths.append(left + right - full_rank)
        return group

    assert visit(tree) == full
    return max(widths)


def recoded_fixture():
    rng = Random(1800)
    scopes = finite_scopes()
    masks = [sum(1 << (v - 1) for v in scope) for scope in scopes]
    dimension = rank(masks)
    assert (len(masks), dimension) == (120, 13)
    # A spare two dimensions in the old cube do not change the code.
    far = 0x5c14312c5cabfc07eb76709163cc97
    for signs in (0, far):
        reduced = reduce_equations((mask, signs >> i & 1) for i, mask in enumerate(masks))
        assert (reduced is None) == bool(signs)
        if reduced is not None:
            word = sum(rhs << (row.bit_length() - 1) for row, rhs in reduced)
            assert direct_loss(clauses_for(scopes, signs),
                               {j + 1: word >> j & 1 for j in range(15)}) == 0
    profiles, tree_profiles, retained = [], [], []
    for trial in range(24):
        rng.shuffle(masks)
        # 22 erased coefficients use 88 of the permitted 90 eighth-cost units.
        surviving = masks[22:]
        basis, chosen = {}, []
        for row in surviving:
            if insert(basis, row):
                chosen.append(row)
        coordinates = coordinate_solver(chosen)
        words = [coordinates(row) for row in surviving]
        if trial % 2:
            # Send the chosen independent rows to an anchored path's edge differences.
            path = [1] + [3 << i for i in range(len(chosen) - 1)]
            words = [apply_columns(path, row) for row in words]
        kept, residual = planar_part(words)
        retained.append(len(kept))
        assert len(residual) >= 98 - 3 * dimension
        order = list(range(len(residual)))
        for _ in range(3):
            rng.shuffle(order)
            widths, _ = profile(residual, order)
            profiles.append(max(widths))
        leaves = [kept] + [[row] for row in residual]
        nodes = list(range(len(leaves)))
        while len(nodes) > 1:
            rng.shuffle(nodes)
            nodes.append((nodes.pop(), nodes.pop()))
        tree_profiles.append(tree_width(nodes[0], leaves))
        # Every three distinct original rows on this fixture are independent.
        # Each group therefore has its own rank-preserving star representation.
        chunks = [words[i:i + 3] for i in range(0, len(words), 3)]
        assert all(rank(chunk) == len(chunk) for chunk in chunks)
        spine = 0
        for index in range(1, len(chunks)):
            spine = (spine, index)
        tree_profiles.append(tree_width(spine, chunks))
    return [(min(values), max(values)) for values in (retained, profiles, tree_profiles)]


def chain_controls():
    sources = [((1, -2, 3), (-4, 5, 6)),
               tuple(tuple(sign * v for v, sign in enumerate(signs, 1))
                     for signs in product((-1, 1), repeat=3))]
    examined = 0
    for source in sources:
        m = len(source)
        n = max(abs(v) for clause in source for v in clause)
        packets = [xor_clauses((n + i + 1, abs(row[0]), n + i + 2), 0)
                   for i, row in enumerate(source)]
        totals = Counter()
        for old in product((0, 1), repeat=n):
            assignment = dict(enumerate(old, 1))
            base = direct_loss(source, assignment)
            counts = Counter()
            for tails in product((0, 1), repeat=m + 1):
                assignment.update(enumerate(tails, n + 1))
                loss = sum(direct_loss(packet, assignment) for packet in packets)
                counts[loss] += 1
                totals[8 * base + loss] += 1
                examined += 1
            assert counts == {j: 2 * comb(m, j) for j in range(m + 1)}
        if m == 8:
            assert min(totals) == 8 and 16 * min(totals) >= 12 * m
        else:
            assert min(totals) == 0
    return examined


if __name__ == "__main__":
    print("Affine pin spaces and largest number of spoiled rows:", pin_controls())
    print("Planar sizes, residual order widths and tree widths:", recoded_fixture())
    print("Literal XOR-chain completions:", chain_controls())
