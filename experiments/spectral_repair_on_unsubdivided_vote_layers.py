"""Run the published signed-pair menu on ordinary balanced stub permutations without a second color."""

from random import Random

import numpy as np

from affine_product_side_search import solve_rows
from signed_literal_votes_on_matching_error_sources import balanced_layer_corner, switched_corners, typed_configuration
from spectral_starts_on_switched_matching_sources import SignedPairStart


def balanced_rows(side, packets, seed, *, matching=False):
    rng = Random(seed)
    typed = [(row, parity, False) for row, parity, _ in typed_configuration(side, packets, rng)]
    layer_masks = [balanced_layer_corner(int(i >= 33), i-33 if i >= 33 else i) for i in range(64)]
    local_masks = [layer_masks[(i//(24*side)) % 64] for i in range(len(typed))]
    indices = []
    if matching:
        occupied = set()
        order = list(range(len(typed)))
        rng.shuffle(order)
        for i in order:
            row = typed[i][0]
            if occupied.isdisjoint(row):
                indices.append(i)
                occupied.update(row)
    rows = switched_corners(typed, indices, 0, rng, relative_masks=local_masks)
    return rows, indices


def pair_kernel_candidates(model):
    """Return the eight vote translations from the unsigned pair kernels when all three identify a type."""
    adjacency = model.blocks.sum(axis=0) % 2
    flips = []
    types = 0
    dimensions = []
    for shore in model.shores:
        outside = sorted(set(range(len(adjacency))) - set(shore))
        equations = [(sum(int(adjacency[i, j]) << bit for bit, j in enumerate(shore)), 0)
                     for i in outside]
        _, basis = solve_rows(equations, len(shore))
        basis = [word for word in basis if word]
        dimensions.append(len(basis))
        if len(basis) != 2:
            continue
        total = (1 << len(shore))-1
        words = {basis[0], basis[1], basis[0] ^ basis[1]}
        if total not in words:
            continue
        orientation = min(words-{total})
        if 2*orientation.bit_count() != len(shore):
            continue
        types |= sum((orientation >> i & 1) << j for i, j in enumerate(shore))
        flips.append(sum(1 << j for j in shore))
    if len(flips) != 3:
        return tuple(dimensions), ()
    center = model.vote ^ types
    return tuple(dimensions), tuple(center ^ (flips[0] if h & 1 else 0)
                                    ^ (flips[1] if h & 2 else 0)
                                    ^ (flips[2] if h & 4 else 0) for h in range(8))


def survey(side, packets=1, seed=319, tape=511, matching=False):
    rows, indices = balanced_rows(side, packets, seed, matching=matching)
    model = SignedPairStart(rows, Random(1))
    types = np.zeros((3*side, 3), dtype=np.int64)
    for i in range(3*side):
        types[i, i//side] = 1 if i % side < side//2 else -1
    residual = max(abs(block @ types).max() for block in model.blocks)
    if not indices:
        assert residual == 0
    initial_hits = hits = starts = moves = 0
    best_initial = best_visited = len(rows)
    cache = {}
    for mask in (None, *range(8)):
        for centered in (False, True):
            for _, direction in model.directions(mask, centered):
                for start in model.starts(direction):
                    key = min(start ^ g for g in model.repair.shifts)
                    if key not in cache:
                        path = list(model.repair.visits(Random(tape), key))
                        initial = min(path[0][2])
                        best = min(min(node[2]) for node in path)
                        index = next((i for i, node in enumerate(path) if 32*min(node[2]) < 3*len(rows)),
                                     len(path)-1)
                        cache[key] = initial, best, index
                        moves += index
                    initial, best, _ = cache[key]
                    initial_hits += 32*initial < 3*len(rows)
                    hits += 32*best < 3*len(rows)
                    best_initial = min(initial, best_initial)
                    best_visited = min(best, best_visited)
                    starts += 1
    return dict(side=side, rows=len(rows), errors=len(indices), null_residual=int(residual),
                starts=starts, distinct=len(cache), initial_hits=initial_hits, hits=hits,
                minimum_initial=best_initial, minimum_visited=best_visited, stopped_moves=moves)


if __name__ == "__main__":
    for n in (8, 16, 32, 64):
        print(survey(n), flush=True)
