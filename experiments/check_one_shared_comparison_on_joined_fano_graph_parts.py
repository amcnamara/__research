"""A connected received coefficient matroid with opposed local optima and linear pin cost."""

from collections import Counter
from itertools import permutations, product
from random import Random

from check_pinned_graph_words_on_connected_fano_and_clique_stars import (
    append_balanced_squares, padded_clique,
)
from check_sat_loss_at_five_row_junctions import print_native
from check_whole_star_interface_words_on_connected_strips import literal_loss
from decoding_exterior_differences_from_three_shared_sites import difference_votes
from local_graph_cuts_after_one_shared_pivot_comparison import (
    SharedComparison, graph_cut_at_unknown_optimum, independent_star_parts, native_shared_word,
)
from rounding_graphic_whole_star_comparisons_after_parity_pins import remove_fano_planes, standard_columns
from signed_cut_decoding_when_original_rows_are_graphic import cut_errors
from small_components_of_the_balanced_exterior import ExteriorComponents


def local_controls():
    def local(z, g, s, target, multiplicity):
        return (sum((a & z).bit_count() % 2 for a in range(1, 8)) +
                multiplicity*(g + (g ^ (z & 1) ^ s ^ target)))
    scores = []
    for s in (0, 1):
        scores.append(min(s + local(z, g, s, 0, 5) + local(w, h, s, 1, 2)
                          for z, g, w, h in product(range(8), range(2), range(8), range(2))))
    assert scores == [2, 5]
    count = 0
    for r, target, s in product(range(1, 9), range(2), range(2)):
        found = min(r*local(z, g, s, target, 1) for z in range(8) for g in range(2))
        assert found == r*(target != s)
        count += 16
    return 512, count


def interface_and_rounding_controls():
    rng = Random(45851)
    partitions = 0
    for _ in range(200):
        owner = [i for i in range(rng.randrange(1, 8)) for _ in range(rng.randrange(1, 5))]
        cols = [rng.randrange(64) for _ in owner]
        parts = independent_star_parts(cols, owner)
        def rank(indices):
            return standard_columns([cols[i] for i in indices])[1]
        assert sum(map(rank, parts)) == rank(range(len(cols)))
        for part in parts:
            owners = sorted({owner[i] for i in part})
            for mask in range(1, 1 << (len(owners)-1)):
                selected = {v for j, v in enumerate(owners) if mask & (1 << j)}
                left = [i for i in part if owner[i] in selected]
                right = [i for i in part if owner[i] not in selected]
                assert rank(left)+rank(right) > rank(part)
                partitions += 1
    edges = [(1, 2)]*65537
    targets = [0] + [1]*65536
    cut, probes = graph_cut_at_unknown_optimum(edges, targets)
    assert len(cut_errors(edges, targets, cut)) == 1 and 1 <= probes <= 18
    return partitions, probes


def special_pairs(rows, index):
    first = rows[30*index:30*index+2]
    p, = set(map(abs, first[0])) & set(map(abs, first[1]))
    return tuple(tuple(abs(x) for x in row if abs(x) != p) for row in first)


def attach_comparison_planes(rows, labels, planted, ports, replicas, anchor, rng):
    """Attach seven primary directions and two joining comparisons at each port."""
    offset = max(c.bit_length() for c in labels.values())
    fresh = max(planted) + 1
    def new_name(label=None):
        nonlocal fresh
        x = fresh
        fresh += 1
        planted[x] = rng.randrange(2)
        if label is not None:
            labels[x] = label
        return x

    points = tuple(range(1, 8))
    matching = next(perm for perm in permutations(points)
                    if all((a & d).bit_count() % 2 == 0 for a, d in zip(points, perm)))
    d = dict(zip(points, matching))
    basis = next((d[1], b, c) for b in points for c in points
                 if b != d[1] and c not in (b, d[1], b ^ d[1]))
    order = (1, 2, 8, 3, 9, 4, 5, 6, 7)
    for i, (u, v, wrong, damaged) in enumerate(ports):
        common = labels[u[0]] ^ labels[u[1]]
        assert labels[v[0]] ^ labels[v[1]] == common
        images = (common, 1 << (offset+2*i), 1 << (offset+2*i+1))
        phi = {0: 0}
        for b, c in zip(basis, images):
            phi.update({j ^ b: val ^ c for j, val in list(phi.items())})
        root = next(anchor)
        sites = {1: root}
        for j in points[1:]:
            sites[j] = new_name(labels[root] ^ phi[j ^ 1])
        primary = {a: [(sites[j], sites[j ^ d[a]]) for j in points
                       if (a & j).bit_count() % 2 and j < (j ^ d[a])] for a in points}
        left, right = primary[1]
        primary[8], primary[9] = [left, u], [right, v]
        direction = {a: phi[d[a]] for a in points} | {8: common, 9: common}
        for copy in range(replicas):
            errors = {9} if wrong else set()
            if damaged and copy == 0:
                errors.add(1)
            append_balanced_squares(rows, order, primary, direction, errors,
                                    anchor, labels, planted, new_name, rng)
    assert len(set(labels.values())) == len(labels)
    assert literal_loss(rows, planted) == 0


def joined_input(q, seed, *, replicas=2, minority_spacing=16):
    rng = Random(seed)
    rows, _, labels, planted = padded_clique(q, rng, None, connect_blocks=True)
    main = len(rows)//30
    t = (2*main + 9*replicas - 1)//(9*replicas)
    # Read the two special ordinary rows of one existing elementary edge.
    u, v = special_pairs(rows, 0)
    common = labels[u[0]] ^ labels[u[1]]
    assert labels[v[0]] ^ labels[v[1]] == common
    first_bit = sum(planted[x] for x in (*u, *v)) % 2
    all_labels = set(labels.values())
    degrees = Counter(abs(x) for row in rows for x in row)
    anchors = [x for x, c in labels.items() if degrees[x] == 2 and (c ^ common) not in all_labels]
    rng.shuffle(anchors)
    assert len(anchors) >= t*(1+63*replicas)
    anchor = iter(anchors)
    ports = [(u, v, i % minority_spacing == 0, False) for i in range(t)]
    attach_comparison_planes(rows, labels, planted, ports, replicas, anchor, rng)
    minority = sum(wrong for _, _, wrong, _ in ports)
    return rows, main, t, minority, first_bit


def check_inputs():
    receipts = []
    native_clauses = 0
    for q in (6, 9, 12):
        r = 2
        rows, main, t, minority, honest_bit = joined_input(q, 62000+q, replicas=r)
        model = SharedComparison(rows)
        assert len(ExteriorComponents(rows).sites) == 1
        assert all(len(block) == 1 for block in model.stars.reduced)
        assert len(independent_star_parts(model.columns, model.owners)) == 1
        assert remove_fano_planes(model.columns, model.log_size) is None
        shared = model.columns[0]
        data = model.charts(shared)
        assert data is not None
        sizes = [c.pivot_count for _, c in data[1]]
        assert sizes.count(9*r) >= t
        prices = [model.values(data, shared, s, semidefinite=False) for s in range(2)]
        assert sum(prices[honest_bit][0]) == r*minority
        assert sum(prices[1-honest_bit][0]) >= 2 + r*(t-minority)
        total = main + 9*r*t
        assert 16*r*minority < total <= 16*(2+r*(t-minority))
        # The shared address cancels from the two opposed preferences.
        # Check each resulting six-address contradiction on the signed print.
        used = set()
        for i, j in zip(range(0, t, 16), (j for j in range(t) if j % 16)):
            for copy in range(r):
                indices = [main + (plane*r+copy)*9 + pos
                           for plane in (i, j) for pos in (0, 2, 4)]
                assert used.isdisjoint(indices)
                used.update(indices)
                mask = bit = 0
                for ind in indices:
                    row, rhs = model.stars.original[ind][0]
                    mask ^= row
                    bit ^= rhs
                assert (mask, bit) == (0, 1)
        assert len(used) == 6*r*minority
        ans = model.solve()
        assert ans.shared == shared and ans.shared_value == honest_bit
        assert ans.result.bad == r*minority and len(ans.result.pins) == t+1
        assert 32*ans.result.cost < 3*len(rows) and literal_loss(rows, ans.result.word) == ans.result.cost
        assert not difference_votes(model.stars.groups)[1]
        receipts.append((q, t, total, tuple(sum(p[0]) for p in prices),
                         ans.result.bad, ans.result.cost))
        if q == 6:
            rng = Random(67431)
            for decorated in (False, True):
                _, last, blocks = print_native(rows, decorated)
                flip = [rng.randrange(2) for _ in range(last+1)]
                native = []
                for block in blocks:
                    for clause in block:
                        row = [-v if flip[abs(v)] else v for v in clause]
                        rng.shuffle(row)
                        native.append(tuple(row))
                rng.shuffle(native)
                decoded = native_shared_word(native)
                assert decoded.result.bad == r*minority
                assert set(decoded.result.word) == {abs(v) for clause in native for v in clause}
                assert literal_loss(native, decoded.result.word) == decoded.result.cost
                assert 32*decoded.result.cost < 3*len(rows)
                native_clauses += len(native)
    return receipts, native_clauses


if __name__ == "__main__":
    print("Two-plane and one-plane shared-bit words", local_controls(), flush=True)
    print("Irreducible star bipartitions and unknown-budget Gram probes", interface_and_rounding_controls(),
          flush=True)
    print("Clique, planes, stars, two chart scores, bad, ordinary loss; native clauses", check_inputs())
