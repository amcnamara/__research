"""Test signed-port capacity on true source matrices and the unchanged stock checker."""

import argparse
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
from tempfile import TemporaryDirectory

from check_a_single_stock_file_on_signed_path_projections import physical_projection
from check_first_negation_on_total_bipartite_matching import rank_by_augmentation
from complementary_matching_ports_in_one_protected_proof import (
    PairedProjection, packed_projection, triangular_projection,
)
from signed_path_projection_into_known_matching_degrees import path_projection, positive_permission_circuit


def matching_mask(n, rows, cols):
    return sum(1 << (i*n+j) for i, j in zip(rows, cols, strict=True))


def old_and_auxiliary_matchings():
    positions = (2, 5, 6, 7)
    truth = {s: bool((s & 9) == 9 or (s & 6) == 6) for s in range(16)}
    target_orders = [(order, matching_mask(3, range(3), order)) for order in permutations(range(3))]
    valid = []
    rejected = []
    for labels in permutations(range(1, 5)):
        cells = list(packed_projection(2).cells)
        for where, label in zip(positions, labels, strict=True):
            cells[where] = -label
        layout = PairedProjection(2, 3, tuple(cells))
        bad = []
        detours = 0
        for source, required in truth.items():
            image = layout.image(source)
            orders = [order for order, mask in target_orders if image & mask == mask]
            detours += sum(order[-1] != 2 for order in orders)
            if bool(orders) != required:
                bad.append(source)
        if bad:
            rejected.append((labels, bad[0]))
        else:
            assert detours == 0
            valid.append(labels)
    assert valid == [(3, 2, 4, 1), (4, 1, 2, 3)]
    return valid, rejected


def three_by_three_detours():
    """Exhaust every placement of four distinct complements on four cross ports."""
    orders = {}
    for p in range(3):
        for q in range(3):
            rows = [i for i in range(3) if i != p]
            cols = [j for j in range(3) if j != q]
            orders[p, q] = [matching_mask(3, rows, selected) for selected in permutations(cols)]
    priced = Counter()
    for support in combinations(range(6), 4):
        incoming = [p for p in support if p < 3]
        outgoing = [j-3 for j in support if j >= 3]
        for labels in permutations(range(9), 4):
            assigned = dict(zip(support, labels, strict=True))
            spoof = next(((p, q, old) for p in incoming for q in outgoing for old in orders[p, q]
                          if not old & ((1 << assigned[p]) | (1 << assigned[3+q]))), None)
            assert spoof is not None
            p, q, old = spoof
            assert old.bit_count() == 2 and all(not old >> (p*3+j) & 1 for j in range(3))
            assert all(not old >> (i*3+q) & 1 for i in range(3))
            priced[len(incoming), len(outgoing)] += 1
    return dict(sorted(priced.items()))


def cyclic_detours():
    count = 0
    for n in range(4, 8):
        for p in range(n):
            for q in range(n):
                rows = [i for i in range(n) if i != p]
                cols = [j for j in range(n) if j != q]
                candidates = [matching_mask(n, rows, cols[k:]+cols[:k]) for k in range(n-1)]
                for f, g in combinations(range(n*n), 2):
                    forbidden = (1 << f) | (1 << g)
                    assert any(not matching & forbidden for matching in candidates)
                    count += 1
    return count


def rank_control():
    checked = 0
    singleton = packed_projection(1)
    assert singleton.cells == path_projection(1).cells == (1, -1, 0, 2)
    assert [rank_by_augmentation(2, singleton.image(z)) for z in (0, 1)] == [1, 2]
    for n in (3, 4):
        layout = packed_projection(n)
        t = layout.size-n
        assert (t-1)*(n+t-2) < n*n <= t*(n+t-1)
        for z in range(1 << (n*n)):
            assert rank_by_augmentation(layout.size, layout.image(z)) == t+rank_by_augmentation(n, z)
            checked += 1
    return checked


def named_reencoding():
    rows = []
    for n in (2, 3, 4):
        inputs = list(range(1 << (n*n))) if n < 4 else [*range(0, 1 << 16, 157), (1 << 16)-1]
        universe = (1 << len(inputs))-1
        wires = [sum(((value >> i) & 1) << k for k, value in enumerate(inputs))
                 for i in range(n*n)]
        for layout in (path_projection(n), packed_projection(n)):
            circuit, output = positive_permission_circuit(layout)
            values = circuit.evaluate(wires, universe)
            inversions = sum(table == 1 and len(parents) == 1 for table, parents in circuit.gates)
            assert inversions == (n*n).bit_length()
            for k, positive in enumerate(inputs):
                missing = ((1 << (n*n))-1) ^ positive
                expected = ((1 << len(output))-1) ^ layout.image(missing)
                actual = sum(((values[wire] >> k) & 1) << j for j, wire in enumerate(output))
                assert actual == expected
            rows.append((n, layout.size, len(inputs), inversions))
    return rows


def all_tiny_witnesses():
    """Restrict every actual Hall set and every perfect matching of each layout."""
    counts = []
    for layout in (path_projection(2), packed_projection(2), triangular_projection(2)):
        m = layout.size
        matchings = cliques = 0
        orders = [(order, matching_mask(m, range(m), order)) for order in permutations(range(m))]
        for old in range(16):
            target = layout.image(old)
            for order, mask in orders:
                if target & mask == mask:
                    pulled = layout.pull_matching(order)
                    assert all((old >> (2*i+j)) & 1 for i, j in enumerate(pulled))
                    matchings += 1
            for bits in range(1 << (2*m)):
                if bits.bit_count() < m+1:
                    continue
                left = {i for i in range(m) if bits >> i & 1}
                right = {j for j in range(m) if bits >> (m+j) & 1}
                if any(target >> (m*i+j) & 1 for i in left for j in right):
                    continue
                a, b = layout.pull_clique(left, right)
                assert len(a)+len(b) >= 3 and all(not (old >> (2*i+j) & 1) for i in a for j in b)
                cliques += 1
        counts.append((m, matchings, cliques))
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--masks", type=int, nargs="+")
    parser.add_argument("--triangular", action="store_true")
    args = parser.parse_args()
    valid, rejected = old_and_auxiliary_matchings()
    print("two viable orders, wrong orders, first spurious source", valid, len(rejected), rejected[0], flush=True)
    print("side-three four-port detours", three_by_three_detours(), flush=True)
    print("larger disjoint detours and exact matching ranks", cyclic_detours(), rank_control(), flush=True)
    print("positive-source re-encodings and measured NOTs", named_reencoding(), flush=True)
    print("all tiny target matchings and Hall sets pulled back", all_tiny_witnesses(), flush=True)
    if args.upstream:
        if args.triangular:
            layout = triangular_projection(2)
            masks = args.masks or [0, 9]
            family = "four signed pairs and six constant-enabled cells"
            counts = (10, 64, 4)
            frozen = "6aa30056f50cda9d94fdbdc9660fa2439c174f512099bc304e4c78799909f0ae"
            baseline = None
        else:
            layout = packed_projection(2)
            masks = args.masks or [0, 9, 6, *(z for z in range(16) if z not in (0, 9, 6))]
            family = "four disjoint signed pairs"
            counts = (4, 36, 3)
            frozen = "153b4d9314beaeb5489272f61ede915a1cd653a12ec0cfdf510c079ff9857d7b"
            baseline = (2, 2, 1)
        with TemporaryDirectory(prefix="paired-stock-matching-") as folder:
            results = physical_projection(args.upstream.resolve(), Path(folder), args.jobs, masks,
                                          layout, layout.proof(), family, counts, frozen,
                                          target_baseline=baseline)
        assert all(result[5] == result[0].bit_count() for result in results)
        if len(results) == 16 and baseline is not None:
            assert sum(r[2] for r in results) == 7 and all(not r[3] for r in results)
            target_accepts = [r[0] for r in results if r[9]]
            assert set(target_accepts) == {6, 15}
            print("known (2,2,1) file on the same target bytes accepted", target_accepts)
