"""Test the original tree cuts against projection tables, sound rectangles and signed native rows."""

import argparse
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from checked_lean_closure import checked_lean
from readout_frontier import basis_insert


@cache
def shapes(start, end):
    """All plane binary bracketings of a labelled interval."""
    if end == start + 1:
        return (start,)
    return tuple((l, r) for k in range(start+1, end)
                 for l in shapes(start, k) for r in shapes(k, end))


def name_tree(shape, order):
    if isinstance(shape, int):
        return order[shape]
    return tuple(name_tree(child, order) for child in shape)


def node_masks(tree):
    below = {}
    def visit(node, path):
        if isinstance(node, int):
            mask = 1 << node
        else:
            mask = visit(node[0], path+(0,)) | visit(node[1], path+(1,))
        below[path] = mask
        return mask
    visit(tree, ())
    return below


def closed_edges(below, threshold):
    """Assign free leaves by decreasing depth, then sort the selected original edges in preorder."""
    available = below[()]
    taken = {}
    for path in sorted((p for p in below if p), key=lambda p: (-len(p), p)):
        group = available & below[path]
        if group.bit_count() >= threshold:
            taken[path] = group
            available ^= group
    return available, [(taken[p], below[p], below[()] ^ below[p]) for p in sorted(taken)]


def inspect_tree(below, ranks, threshold):
    root, cuts = closed_edges(below, threshold)
    full = below[()]
    budget = 2*(threshold-1)
    assert root.bit_count() <= budget
    past = root
    positive_deficits, charged, total = ranks[root], 0, ranks[root]
    for piece, shore, outside in cuts:
        assert piece & ~shore == past & ~outside == past & piece == 0
        assert threshold <= piece.bit_count() <= budget
        width = ranks[shore]+ranks[outside]-ranks[full]
        new_rank = ranks[past | piece]-ranks[past]
        assert max(0, ranks[piece]-width) <= new_rank
        positive_deficits += max(0, ranks[piece]-width)
        charged += width
        total += ranks[piece]
        past |= piece
    assert past == full and positive_deficits <= ranks[full] and total <= ranks[full]+charged
    return root == 0, len(cuts)


def signed_projection_words(offset, columns=(1, 2, 4, 8, 5, 10)):
    # The word is obtained by evaluating all six explicit linear forms on all sixteen inputs.
    return [offset ^ sum(((x & v).bit_count() % 2) << i for i, v in enumerate(columns))
            for x in range(16)]


def finite_trees():
    words = signed_projection_words(0b101011)
    ranks = [(len({x & mask for x in words})).bit_length()-1 for mask in range(64)]
    tree = (((0, 1), (2, 3)), (4, 5))
    root, cuts = closed_edges(node_masks(tree), 2)
    assert root == 0 and [e[0] for e in cuts] == [3, 12, 48]
    a, b, c = (e[0] for e in cuts)
    assert ranks[a]+ranks[c] == ranks[a | c]
    assert ranks[b]+ranks[c] == ranks[b | c]
    assert ranks[a | b]+ranks[c]-ranks[63] == 2
    histories = empty = tested_cuts = 0
    for shape in shapes(0, 6):
        for order in permutations(range(6)):
            below = node_masks(name_tree(shape, order))
            for threshold in (2, 3):
                was_empty, count = inspect_tree(below, ranks, threshold)
                histories += 1
                empty += was_empty
                tested_cuts += count
    return histories, empty, tested_cuts


def rectangle_controls():
    # Compute the classes from complete allowed suffix lists rather than a common basis.
    cuts, counts, sound_states, menus = 0, 0, 0, 0
    for offset in range(64):
        words = signed_projection_words(offset)
        for side in range(1, 63):
            fibers = {x & side: frozenset(y & (63 ^ side) for y in words if (y & side) == (x & side))
                      for x in words}
            classes = set(fibers.values())
            assert sum(map(len, classes)) == len(set.union(*(set(c) for c in classes)))
            sizes = [sum(fibers[x & side] == cls for x in words) for cls in classes]
            assert set(sizes) == {16//len(classes)}
            cuts += 1
            counts += len(sizes)
    # One six-site cut has four classes, four allowed completions per class.
    words = signed_projection_words(43)
    projected = [(x >> 4, x & 15) for x in words]
    relation = set(projected)
    sound = []
    for lm in range(1, 16):
        left = [x for x in range(4) if lm >> x & 1]
        common = [y for y in range(16) if all((x, y) in relation for x in left)]
        for k in range(1, len(common)+1):
            for right in combinations(common, k):
                rectangle = set(product(left, right))
                assert rectangle <= relation
                hits = sum(1 << j for j, word in enumerate(projected) if word in rectangle)
                sound.append(hits)
    assert len(sound) == 60
    sound_states += len(sound)
    for size in (1, 2, 3):
        best = 0
        for menu in combinations(sound, size):
            union = 0
            for hits in menu:
                union |= hits
            best = max(best, union.bit_count())
            menus += 1
        assert Fraction(best, 16) == Fraction(size, 4)
    return cuts, counts, sound_states, menus


def actual_stars():
    # Two copies of each of A=(x,z), B=(y,z), C=(x,y). The 19 successive
    # comparisons in a C star equal the sum of the A and B comparisons after the sign offset.
    rng = Random(407)
    names, clauses, feature = 6, [], []
    def fresh():
        nonlocal names
        names += 1
        return names
    sites = [[[fresh() for _ in range(3)] for _ in range(20)] for _ in range(2)]
    for star in range(6):
        family, rep = divmod(star, 2)
        signed = []
        for j in range(30):
            if j < 20:
                x, y, z = sites[rep][j]
                a, b = ((x,z), (y,z), (x,y))[family]
            else:
                a, b = fresh(), fresh()
            flip_a, flip_b = rng.randrange(2), rng.randrange(2)
            row = ((-1)**(j % 2)*(star+1), (-1)**flip_a*a, (-1)**flip_b*b)
            clauses.append(row)
            if j < 20:
                signed.append(((1 << (a-1)) | (1 << (b-1)), 1 ^ flip_a ^ flip_b ^ (j % 2)))
        feature.append([(u ^ v, a ^ b) for (u,a),(v,b) in zip(signed, signed[1:])])
    def rank(mask):
        basis = {}
        for star, block in enumerate(feature):
            if mask >> star & 1:
                for v, _ in block:
                    basis_insert(basis, v)
        return len(basis)
    ranks = [rank(mask) for mask in range(64)]
    assert all(ranks[m] == 19*m.bit_count() for m in range(64) if m.bit_count() <= 2)
    assert ranks[3]+ranks[48] == ranks[51] and ranks[12]+ranks[48] == ranks[60]
    assert ranks[15]+ranks[48]-ranks[63] == 38
    assert inspect_tree(node_masks((((0, 1), (2, 3)), (4, 5))), ranks, 2) == (True, 3)
    rows_count, signs = [], 0
    for decorated in (False, True):
        _, _, blocks = print_native(clauses, decorated)
        expected_stride = 7 if decorated else 5
        received = [tuple(block[j*expected_stride][2] for j in range(3)) for block in blocks]
        assert received == clauses
        rows_count.append(sum(map(len, blocks)))
        for word in [0, (1 << names)-1]+[rng.getrandbits(names) for _ in range(40)]:
            marks = []
            for i, block in enumerate(feature):
                actual = []
                for p, s, t in received[30*i:30*i+20]:
                    u = (word >> (abs(s)-1) & 1) ^ (s < 0)
                    v = (word >> (abs(t)-1) & 1) ^ (t < 0)
                    actual.append((u == v) ^ (p < 0))
                observed = tuple(int(a ^ b) for a, b in zip(actual, actual[1:]))
                assert observed == tuple((word & mask).bit_count() % 2 ^ bias for mask, bias in block)
                marks.append(tuple(x ^ bias for x, (_, bias) in zip(observed, block)))
                signs += len(observed)
            for j in range(2):
                assert marks[j+4] == tuple(x ^ y for x, y in zip(marks[j], marks[j+2]))
    return ranks[48], rows_count, signs


def lean_tree(node):
    if isinstance(node, int):
        return f"(.leaf {node})"
    return f"(.fork {lean_tree(node[0])} {lean_tree(node[1])})"


def kernel_controls(executable):
    lines = ["import StarTreeRankDeficit", "open StarTree",
             "def mask (xs : List Nat) := xs.foldl (fun v i => v ||| (1 <<< i)) 0",
             "def marks (t : Tree Nat) (a : Nat) := let g := gather a t []; " +
             "(mask g.loose, g.cuts.map (fun e => (mask e.piece, mask e.below, mask e.outside)))"]
    rng = Random(127)
    cases = 0
    for shape in shapes(0, 6):
        tree = name_tree(shape, rng.sample(range(6), 6))
        for a in (2, 3):
            loose, cuts = closed_edges(node_masks(tree), a)
            entries = "["+",".join(f"({p},{s},{o})" for p,s,o in cuts)+"]"
            lines.append(f"#guard marks {lean_tree(tree)} {a} == ({loose},{entries})")
            cases += 1
    rank_names = ("gather_valid", "gather_sized", "preorder_deficit", "tree_positive_deficits", "tree_width")
    lines.extend("#print axioms StarTree."+name for name in rank_names)
    with checked_lean(executable, "StarTreeRankDeficit") as (version, _, run):
        result = run("\n".join(lines))
        assert result.count("[propext, Quot.sound]") == 4 and result.count("[propext]") == 1
    with checked_lean(executable, "StarTreeRectangleCoverage") as (_, _, run):
        result = run("import StarTreeRectangleCoverage\n#print axioms StarTree.sound_tree_state_capacity\n")
        assert "[propext, Quot.sound]" in result
    concrete = ["import StarTreeBinaryRank", "#print axioms StarTree.Binary.signed_star_tree_width"]
    for columns in range(1, 6):
        for length in range(9):
            for _ in range(4):
                masks = [rng.randrange(1 << columns) for _ in range(length)]
                outputs = {tuple((word & v).bit_count() % 2 for v in masks) for word in range(1 << columns)}
                d = len(outputs).bit_length()-1
                assert 1 << d == len(outputs)
                concrete.append(f"#guard StarTree.Binary.rank {masks} == {d}")
    with checked_lean(executable, "StarTreeBinaryRank") as (_, _, run):
        result = run("\n".join(concrete))
        assert "[propext, Quot.sound]" in result
    return version, cases, len(concrete)-2


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", help="path to the project's pinned Lean 4.19.0")
    args = parser.parse_args()
    print("Ordered groupings, empty roots and original edge charges", finite_trees())
    print("Signed cuts, class masses, sound rectangles and exact menus", rectangle_controls())
    print("Joint common rank, microscopic row counts and signed comparisons", actual_stars())
    if args.lean:
        print("Kernel version, independently enumerated groupings and binary ranks", kernel_controls(args.lean))
