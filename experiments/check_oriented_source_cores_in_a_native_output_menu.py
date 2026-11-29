"""Exhaust literal block failures, retained-row projections, weighted source cores and hard menus."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native, literal_masks
from oriented_source_cores_in_a_native_output_menu import (
    minimum_failed_weight, oriented_rows, projected_source_sets, round_pair, symmetrized_miss,
)


def local_patterns(mode, stats):
    _, n, blocks = print_native([(1,2,3)],mode)
    masks = literal_masks(blocks[0])
    patterns = {}
    for truth, anchor in product(range(8),range(2)):
        seen = set()
        for private in range(1<<(n-4)):
            word = truth | (anchor<<3) | (private<<4)
            lost = sum(1<<i for i,(pos,neg) in enumerate(masks)
                       if word & pos == 0 and word & neg == neg)
            seen.add(lost)
            stats["literal block row evaluations"] += len(masks)
        patterns[truth,anchor] = tuple(sorted(seen,key=int.bit_count))
        if truth:
            assert 0 in seen
        else:
            alternatives = oriented_rows(mode,anchor)
            kit = sum(1<<j for j in alternatives)
            assert all(kit & lost for lost in seen)
            assert all(1<<j in seen for j in alternatives)

    rng = Random(719+mode)
    for _ in range(60):
        weights = [rng.randrange(20) for _ in masks]
        for truth, a in product(range(8),range(2)):
            actual = min(sum(weights[i] for i in range(len(masks)) if failure>>i&1)
                         for failure in patterns[truth,a])
            assert actual == minimum_failed_weight([] if truth else [0],[weights],mode,a)
            stats["nonnegative weighted native optima"] += 1
    return patterns


def mixed_core(mode, patterns, stats):
    source = [tuple(-j if mask>>i&1 else j for i,j in enumerate((1,2,v)))
              for v in (3,4) for mask in range(8)]
    failed = [sum(1<<x for x in range(16) if all((x>>(abs(v)-1)&1) != (v>0) for v in c))
              for c in source]
    cover = [0]*(1<<len(source))
    for selected in range(1,len(cover)):
        low = selected & -selected
        cover[selected] = cover[selected^low] | failed[low.bit_length()-1]
    full = (1<<16)-1
    mus = [s for s,v in enumerate(cover) if v==full and all(
        cover[s^(1<<j)]!=full for j in range(len(source)) if s>>j&1)]
    assert len(mus)==16 and {s.bit_count() for s in mus}=={8}
    stats["source subformulas tested for satisfiability"] += len(cover)
    kits = [sum(1<<j for j in oriented_rows(mode,a)) for a in range(2)]
    width = 25 if mode else 19
    sets = set()
    for first,second in product(mus,repeat=2):
        pieces = tuple((kits[0] if first>>i&1 else 0) | (kits[1] if second>>i&1 else 0)
                       for i in range(len(source)))
        assert sum(v.bit_count() for v in pieces) == 80
        both = projected_source_sets(pieces,mode)
        assert [sum(1<<i for i in row) for row in both] == [first,second]
        for i, piece in enumerate(pieces):
            for native in range(width):
                if piece>>native&1:
                    side = int(bool(kits[1] & (1<<native)))
                    assert cover[(first,second)[side] ^ (1<<i)] != full
                    stats["single-row deletions restoring a source witness"] += 1
        sets.add(pieces)
    assert len(sets)==256

    @lru_cache(None)
    def feasible(a, retained):
        return any(not f & retained for f in patterns[0,a])
    rng = Random(7153)
    for trial in range(280):
        kept = [rng.getrandbits(width) for _ in source]
        for i in range(len(kept)):
            for kit in kits:
                if rng.randrange(3):
                    kept[i] |= kit
        projections = projected_source_sets(kept,mode)
        for a in range(2):
            idx = sum(1<<i for i in projections[a])
            for x in range(16):
                actual = all(feasible(a,kept[i]) for i in range(len(source)) if failed[i]>>x&1)
                assert actual == (not (cover[idx]>>x&1))
                stats["conditional retained-row satisfiability checks"] += 1
    for trial in range(32):
        weights = [[1+rng.randrange(8) for _ in range(width)] for _ in source]
        oriented = [[sum(w[j] for j in oriented_rows(mode,a)) for w in weights] for a in range(2)]
        each = [min(sum(w[i] for i in range(16) if s>>i&1) for s in mus) for w in oriented]
        exact = min(sum(weights[i][j] for i,w in enumerate(v) for j in range(width) if w>>j&1)
                    for v in sets)
        assert sum(each)==exact
        stats["weighted minimum-core decompositions"] += 1


def menu_rounding(stats):
    # Enumerate budget-preserving swaps and verify the improvement for every same-anchor failed set.
    for counts in product(range(6),repeat=4):
        moves = round_pair(counts)
        if not moves:
            continue
        assert sum(prob for prob,_ in moves)==1
        for prob, child in moves:
            assert sum(child)==sum(counts)
            assert sum(0<v<5 for v in child) < sum(0<v<5 for v in counts)
        for side in ((0,1),(2,3)):
            for size in range(3):
                for bad in combinations(side,size):
                    old = symmetrized_miss(counts,bad)
                    new = sum(prob*symmetrized_miss(child,bad) for prob,child in moves)
                    assert new<=old
                    stats["strict rounded miss improvements" if new<old else "preserved rounded misses"] += 1
    # A true eight-corner input has 80 individually attainable singleton failures. The uniform
    # menu gives every singleton exactly M/80 and every other possible set at least that.
    for limit in range(81):
        for row in range(80):
            hits = sum(any((start+j)%80==row for j in range(limit)) for start in range(80))
            assert Fraction(hits,80) == Fraction(limit,80)
            stats["sharp proper native menu endpoints"] += 1


def main():
    stats = Counter()
    for mode in (False,True):
        patterns = local_patterns(mode,stats)
        mixed_core(mode,patterns,stats)
    menu_rounding(stats)
    for k,v in stats.items():
        print(v,k)


if __name__=="__main__":
    main()
