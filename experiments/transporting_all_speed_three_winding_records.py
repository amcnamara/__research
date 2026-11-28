"""Reserve exact native mass for every speed-three twisted record using disjoint local parents."""

from collections import Counter
from functools import lru_cache
from math import comb
from random import SystemRandom

from directed_walls_on_the_cold_torus import PeriodicStrip, lift_columns
from near_double_width_winding_transport import COLD, excess
from replica_exchange_on_four_row_winding_records import pinned
from straight_walls_on_the_cold_torus import column_defects


HEIGHTS = (0, 1, 3, 7, 15, 14, 12, 8)
VERTICAL = tuple(tuple(column_defects(x, s).bit_count() for x in range(16)) for s in range(2))
QUOTA = 7


def local_path(start, steps):
    z = start
    path = [HEIGHTS[z]]
    for j in range(8):
        z = (z+(3 if steps & (1 << j) else -3)) % 8
        path.append(HEIGHTS[z])
    return tuple(path)


def candidate_parents(target, max_energy, radius):
    """Pack the seven internal source columns, with zero at both ends."""
    moves = []
    for j, (x, y) in enumerate(zip(target, target[1:])):
        moves.append([[(z, VERTICAL[0][v]+(v^z).bit_count(),
                        VERTICAL[1][x^v]+(x^y^v^z).bit_count())
                       for z in (range(16) if j < 7 else (0,))] for v in range(16)])

    @lru_cache(None)
    def required(j, state, budget):
        if j == 8:
            return 0
        return min((cost+required(j+1, after, budget-edits)
                    for after, cost, edits in moves[j][state] if edits <= budget), default=100)

    parents = []

    def visit(j, state, energy, budget, word):
        if j == 8:
            parents.append(word)
            return
        for after, cost, edits in moves[j][state]:
            if edits <= budget and cost+required(j+1, after, budget-edits) <= energy:
                visit(j+1, after, energy-cost, budget-edits, word | (after << (4*j)))

    visit(0, 0, max_energy, radius, 0)
    return parents


def rotate_packed(word):
    return ((word & 0x7777777) << 1) | ((word & 0x8888888) >> 3)


@lru_cache(2)
def local_menu(compressed):
    """Seven distinct source words per path, disjoint for all 2,048 local paths."""
    energy, radius = (32, 12) if compressed else (24, 16)
    candidates = {}
    for steps in range(256):
        parents = candidate_parents(local_path(0, steps), energy, radius)
        for start in range(8):
            candidates[start, steps] = parents
            parents = [rotate_packed(z) for z in parents]
    incidence = Counter(p for row in candidates.values() for p in row)
    owners, by_path = {}, {}
    for path in sorted(candidates, key=lambda k: (len(candidates[k]), k)):
        selected = []
        for word in sorted(candidates[path], key=lambda p: (incidence[p], p)):
            if word in owners:
                continue
            owners[word] = path
            selected.append(word)
            if len(selected) == QUOTA:
                break
        if len(selected) != QUOTA:
            raise ArithmeticError("the finite parent matching did not fill its quota")
        by_path[path] = tuple(selected)
    stats = (sum(map(len, candidates.values())), len(incidence), min(map(len, candidates.values())),
             max(map(len, candidates.values())))
    return by_path, owners, stats


def regular(target):
    return is_fast_block((*target, target[0]))


def compressed_count(blocks, exceptions):
    return blocks//(4096 if exceptions else 800)


def is_fast_block(path):
    return all(v in HEIGHTS for v in path) and all((a^b).bit_count() == 3 for a, b in zip(path, path[1:]))


def exception_height(a, b):
    return min(HEIGHTS, key=lambda h: (a^h).bit_count()+(b^h).bit_count())


def exception_parent(path):
    height = exception_height(path[0], path[-1])
    return (0, *(z^height for z in path[1:-1]), 0)


def exception_positions(word):
    closed = (*word, word[0])
    return [i for i in range(len(word)//8) if not is_fast_block(closed[8*i:8*i+9])]


def decode_source(source, exceptions=None):
    """Recover the assigned target for a choice of exceptional tiles and endpoints."""
    exceptions = {} if exceptions is None else exceptions
    m = len(source)//8
    paths = []
    for i in range(m):
        block = source[8*i:8*i+8]
        if block[0] != 0:
            return None
        if i in exceptions:
            a, b = exceptions[i]
            height = exception_height(a, b)
            path = (a, *(v^height for v in block[1:]), b)
            if is_fast_block(path):
                return None
            paths.append(path)
            continue
        key = sum(v << (4*j) for j, v in enumerate(block[1:]))
        owner = local_menu(i < compressed_count(m, len(exceptions)))[1].get(key)
        if owner is None:
            return None
        paths.append(local_path(*owner))
    if paths[0][0] & 1 or any(a[-1] != b[0] for a, b in zip(paths, (*paths[1:], paths[0]))):
        return None
    return tuple(z for block in paths for z in block[:-1])


class SpeedThreeEditor:
    def __init__(self, width):
        if width < 8 or width % 8:
            raise ValueError("the tile transport needs a positive multiple of eight columns")
        self.width = width
        self.source = PeriodicStrip(width, COLD, "trivial")
        self.target = PeriodicStrip(width, COLD, "target")
        self.partition_ratio = self.source.partition/(self.target.partition/COLD**width)
        m = width//8
        self.subset_counts = [comb(m, k) for k in range(m//2048+1)]
        self.subsets = sum(self.subset_counts)

    def chance(self, source, target, errors):
        scale = self.subsets*256**errors
        return scale*self.partition_ratio*COLD**(excess(target, 1)-excess(source, 0))/QUOTA**(self.width//8-errors)

    def edit(self, source, rng=None):
        rng = SystemRandom() if rng is None else rng
        if len(source) != self.width or any(z not in range(16) for z in source):
            raise ValueError("expected a complete trivial-sector record")
        source = pinned(source)
        m = self.width//8
        choice = rng.randrange(self.subsets)
        errors = 0
        while choice >= self.subset_counts[errors]:
            choice -= self.subset_counts[errors]
            errors += 1
        exceptions = {i: (rng.randrange(16), rng.randrange(16)) for i in rng.sample(range(m), errors)}
        target = decode_source(source, exceptions)
        if target is not None:
            probability = self.chance(source, target, errors)
            assert 0 < probability <= 1
            if rng.randrange(probability.denominator) < probability.numerator:
                return target
        bad = set(exception_positions(source))
        needed = m//2048+1-len(bad)
        if needed <= 0:
            return source
        result = list(source)
        for i in range(m):
            if i not in bad:
                result[8*i+1] ^= 1
                needed -= 1
                if not needed:
                    break
        return tuple(result)

    def draw_native(self, model, rng=None):
        rng = SystemRandom() if rng is None else rng
        source = self.source.draw(rng)
        target = self.edit(source, rng)
        return source, target, lift_columns(model, target, rng)
