"""Clipped counts from arbitrary tagged preimages on actual and hostile tables.

No asymptotic inversion algorithm is postulated by this file. The finite
inverse in the larger check explicitly indexes the whole table.
"""

from collections import Counter
from itertools import product
from random import Random

import numpy as np

from check_coverage_of_an_unordered_clock_sampler import M, Q, clipped


def observed(cells, tags, cap, proposed):
    """Echoing any seed is permitted. Count only reverified tagged pairs."""
    used = Counter()
    accepted = {}
    for key, seed in proposed.items():
        if seed is not None and 0 <= seed < len(cells) and key == (cells[seed], tags[seed]):
            accepted[key] = seed
            if used[key[0]] < cap:
                used[key[0]] += 1
    keys = tuple(zip(cells, tags))
    failed = sum(key not in accepted for key in keys)
    best, excess = clipped(cap, cells)
    excluded = set(excess)
    first = Counter(key for j, key in enumerate(keys) if j not in excluded)
    colliding = sum(n for n in first.values() if n > 1)
    short = sum(best.values()) - sum(used.values())
    assert used <= best and 0 <= short <= failed + colliding
    outside = sum(seed in excluded for seed in accepted.values())
    return failed, colliding, short, outside, sum(used.values())


def all_inverses():
    checks = outside = sharp = 0
    for cells in product(range(2), repeat=4):
        best, _ = clipped(2, cells)
        all_collisions = 0
        for mask in range(4):
            tags = tuple((mask & seed).bit_count() & 1 for seed in range(4))
            for back in product(range(4), repeat=4):
                proposed = dict(zip(product(range(2), repeat=2), back))
                miss, collide, short, extra, _ = observed(cells, tags, 2, proposed)
                checks += 1
                outside += extra > 0
                sharp += short == miss + collide and short > 0
            all_collisions += collide
        # For cap two, each selected seed has at most one selected rival.
        assert 2 * all_collisions <= 4 * sum(best.values())
    assert outside and sharp
    print("all inverse tables", checks, "with unselected returns", outside,
          "sharp with losses", sharp)


def sample_replay():
    """Same unsorted 18-bit seeds as anchors() in the parent sampler check."""
    x, y = np.indices((Q, Q))
    actual, decoy = x ^ M[y, 11] ^ 91, x ^ M[y, 43] ^ 91
    vals = np.where(x < 128, actual, decoy)
    cap = 4
    cells = []
    for i, j in product(range(Q), repeat=2):
        a = i + int(i % 32 == 0)
        cells.extend([(a, j, int(vals[a, j]))] * cap)
    Random(27).shuffle(cells)
    top, extra = clipped(cap, cells)
    assert len(cells) == 1 << 18 and len(extra) == len(cells)//32
    old = observed(cells, [0] * len(cells), cap, {(c, 0): i for i, c in enumerate(cells)})
    assert old[0] == 0 and old[4] * cap == sum(top.values())
    rng = Random(456)
    # Scaled parameters eta=1/32, B=16*cap/eta.
    masks = [rng.randrange(len(cells)) for _ in range(11)]
    tags = [sum(((j & m).bit_count() & 1) << i for i, m in enumerate(masks))
            for j in range(len(cells))]
    assert len(set(tags)) == 2048
    back = {key: j for j, key in enumerate(zip(cells, tags))}
    seen = observed(cells, tags, cap, back)
    # Every seed at the erased tags fails. All other verified answers
    # use the LAST matching seed, even in crowded cells.
    bad = {key: (v if key[1] & 511 else None) for key, v in back.items()}
    partial = observed(cells, tags, cap, bad)
    n = len(cells)
    assert seen[0] == 0 and seen[1] * 2048 <= cap * n
    assert partial[0] * 512 == n and partial[2] * 128 < n
    assert partial[3] > 0
    print("18-bit seeds, clipped total", sum(top.values()),
          "verified mass without tags", old[4])
    print("tagged, misses collisions shortfall outside total", seen, partial)


def products():
    """Arbitrary two-coordinate success events on four equally likely outputs."""
    trials = rare = mixed = 0
    for mask in range(1, 1 << 16):
        yes = mask.bit_count()
        incidence = [0] * 4
        for i, j in product(range(4), repeat=2):
            if mask >> (4*i+j) & 1:
                incidence[i] += 1
                incidence[j] += 1
        # alpha(x)=incidence/8 vs Pr[success]/(2*2)=yes/64.
        low = {i for i, a in enumerate(incidence) if a * 8 < yes}
        bad_hits = sum((mask >> (4*i+j)) & 1 for i, j in product(range(4), repeat=2)
                       if i in low or j in low)
        assert bad_hits * 2 <= yes
        assert yes <= 2 * (4 - len(low))**2
        trials += 1
        rare += bool(low)
        mixed += bad_hits > 0
    assert mixed > 0
    print("product success sets", trials, "with rare input", rare,
          "successes involving rare inputs", mixed)


if __name__ == "__main__":
    all_inverses()
    sample_replay()
    products()
