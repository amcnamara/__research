"""Exercise excess-sensitive extraction and the one-extra column merger."""

from collections import Counter
from itertools import permutations
from math import comb
from random import Random

from check_minimax_depth_for_one_original_matching_mask import execution
from fixed_permission_masks_on_numbered_matching_supergraphs import permutation_edges
from selecting_one_permission_mask_from_original_matching_entries import (
    one_extra_named_mask, parked_row_mask, perfect_matching,
)


def inspect(n, z, matchable):
    picked, cost = execution(n, z, parked_row_mask)
    assert bool(picked and picked & z == picked) == matchable
    assert cost <= n*n - 1
    if not matchable:
        return cost, None
    s = min(sum(((z >> (i*n)) & ((1 << n)-1)).bit_count() > 1 for i in range(n)), n-1)
    assert cost <= comb(n+1, 2) - 1 + s*(2*n-s-1)//2
    if z.bit_count() > n+1:
        return cost, None
    named, sparse_cost = execution(n, z, one_extra_named_mask)
    assert named == picked and sparse_cost <= comb(n, 2) + n - 1
    return cost, sparse_cost


def run():
    rng = Random(90212)
    for n in (2, 3, 4, 8, 19):
        if n <= 4:
            matches = tuple(permutation_edges(pi) for pi in permutations(range(n)))
            boards = range(1 << (n*n))
        else:
            boards = []
            for _ in range(150):
                p = permutation_edges(rng.sample(range(n), n))
                for k in (0, 1, n//2, n-1, n+1):
                    other = [i for i in range(n*n) if not (p >> i & 1)]
                    extra = sum(1 << i for i in rng.sample(other, k))
                    boards.append(extra | p)
            matches = ()
        maximum = Counter()
        counts = Counter()
        for z in boards:
            matchable = any(z & p == p for p in matches) if matches else bool(perfect_matching(n, z))
            price, sparse = inspect(n, z, matchable)
            key = z.bit_count() - n if matchable else -1
            maximum[key] = max(price, maximum[key])
            counts[key] += 1
            if sparse is not None:
                maximum["one-extra named"] = max(sparse, maximum["one-extra named"])
        print("Side, boards, pure/one-extra trials, parking maxima there, one-extra named maximum,"
              " maximum over all trials:", n, len(boards), (counts[0], counts[1]),
              (maximum[0], maximum[1]), maximum["one-extra named"], max(maximum.values()), flush=True)


if __name__ == "__main__":
    run()
