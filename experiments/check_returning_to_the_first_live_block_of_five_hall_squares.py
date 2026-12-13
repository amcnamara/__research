"""Both delayed departures share one tail. A fixed exit tag cannot extend."""

from collections import Counter
from functools import cache
from itertools import combinations, product

from check_majority_at_the_last_square_of_five_hall_blocks import (
    CLOSED, COST, LOCAL, OLD, WORDS, le, lift, reports, selector, set_bits, submasks, vote,
)

BITS = (510, 509)
SYM = (*BITS, 508)
TAILS = tuple(product(SYM, repeat=4))
ERASED = (0,)*4
LOWER = sorted(set(submasks(485)) | set(submasks(500)))
HEADS = sorted(set(LOWER) | set(LOCAL))
EXIT = lift(15, 12, 3, 54)
PRIORITY = sorted({w for h in WORDS for w in reports(h)})
LEAVES = {325: 1, 432: 0}


def legal(gs, word):
    return word.bit_count() == 16 and all(
        OLD(gs, i, j) for i, j in combinations(set_bits(word), 2))


@cache
def label(g, tail):
    if tail == ERASED:
        # A priority list of the 15 local four-sets suffices here.
        assert len(PRIORITY) == 15 and COST[g]
        chosen = min(reports(g))
        return 15-PRIORITY.index(chosen), lift(15, 0, 3, chosen)
    if g in LOCAL:
        return selector((g,)+tail)
    assert g in LOWER
    known = tuple(map(vote, tail[:3]))
    def wins(value):
        return known.count(value) >= 2
    if not COST[g]:
        return 18, EXIT
    if g in LEAVES:
        return 18 + wins(LEAVES[g]), EXIT
    if COST[g] == 1:
        w, = reports(g)
        return 19, lift(15, 0, 3, w)
    if g in (485, 500):
        high = wins(int(g == 485))
        return 20 + high, lift(15, 0, 3, 60 if high else 39)
    assert COST[g] == 2
    if 39 in WORDS[g]:
        return 20, lift(15, 0, 3, 39)
    assert g in (453, 496)
    return 19 + wins(int(g == 453)), lift(15, 0, 3, 60)


def order():
    ys = TAILS+(ERASED,)
    stats = Counter()
    for g, y in product(HEADS, ys):
        if not COST[g] and y == ERASED:
            continue
        height, w = label(g, y)
        assert sum(COST[v] for v in (g,)+y) <= height <= 27
        assert legal((g,)+y, w)
        stats["words"] += 1
    tail_pairs = [(y,z) for y in ys for z in ys if all(map(le, z, y))]
    for g, h in product(HEADS, repeat=2):
        if le(h, g):
            for y, z in tail_pairs:
                if not COST[h] and z == ERASED:
                    continue
                a, w = label(g, y)
                b, u = label(h, z)
                assert b + (w != u) <= a, (g,h,y,z,a,b,w,u)
                stats["pairs"] += 1
                stats["changes"] += w != u
    print("First masks, lower submasks, table", len(HEADS), len(LOWER), stats)


def projections():
    levels = Counter()
    for g in HEADS:
        for fixed, symbol in product(range(4), SYM):
            eligible = [y for y in TAILS if y[fixed] == symbol
                        and all(v in BITS for j, v in enumerate(y) if j != fixed)]
            assert len(eligible) == 8
            count = sum(label(g, y)[0] >= 18+COST[g] for y in eligible)
            assert count >= 2, (g, fixed, symbol)
            levels[count] += 1
    print("Triple tests by number of high corners", levels)


def shared():
    cases = Counter()
    for tail in product(BITS, repeat=4):
        b = int(sum(map(vote, tail[:3])) >= 2)
        top = (509,)+tail
        prefix = [top[:i]+(511,)*(5-i) for i in range(6)]
        cont = ((493,485,453,325), (508,500,496,432))[b]
        path = prefix + [(g,)+tail for g in cont]
        answers = [selector(gs) for gs in prefix]+[label(g, tail) for g in cont]
        assert [k for k, _ in answers] == list(range(27,17,-1))
        for gs, (_, w) in zip(path, answers, strict=True):
            assert legal(gs, w)
        for gs, (_, w) in zip(path[1:], answers[:-1], strict=True):
            assert not legal(gs, w)
        for leaf in LEAVES:
            same = label(leaf, tail)
            assert same[1] == EXIT and label(0, tail) == (18,EXIT)
            assert not legal((leaf,)+ERASED, EXIT)
            assert legal((leaf,)+ERASED, label(leaf, ERASED)[1])
        cases[cont] += 1
    assert sorted(cases.values()) == [8,8]
    print("Paths with nine forced changes and a live return", cases)

def stars():
    # Let a first mask and one of the two majorities have height
    # at most price+1 on all eight binary tails. An intersection at
    # the floor can fix only bits agreeing with ONE orientation.
    sizes = Counter()
    for sign in (0, 1):
        profiles = [x for x in range(16)
                    if ((x & 7).bit_count() >= 2) == bool(sign)]
        for o in range(16):
            forced = [x for x in profiles if x != o]
            hubs = [x for x in profiles if (x ^ o) & 8]
            assert len(hubs) == 4
            for x in forced:
                assert any((x ^ o) & (h ^ o) for h in hubs)
            sizes[len(forced)] += 1
            for tag in range(4):
                counts = [sum((x >> tag & 1) == b for x in forced)
                          for b in range(2)]
                if min(counts) < 2:
                    assert tag < 3 and counts[sign] == 6 and counts[1-sign] == 1
                if tag == 3:
                    assert min(counts) >= 3

    # A repeated local report, even a surplus one, has to survive
    # every price-four submask of the given puncture.
    good = []
    for m in BITS:
        keep = [h for h in submasks(m) if COST[h] == 4]
        good.append(set.intersection(*(set(WORDS[h]) for h in keep)))
    assert good == [{54},{46}]
    print("Common profiles per majority and orientation", sizes, "favorites", good)

    # The actual lost word points to the extra comparisons.
    for g in LEAVES:
        sign = 1-LEAVES[g]
        u = (BITS[sign], BITS[sign], 510, 509)
        v = (BITS[sign], BITS[sign], 509, 509)
        assert label(g,u) == label(g,v) == (18,EXIT)
        for y in (u,v):
            new = (g,)+y[:3]+(493,)
            assert sum(COST[a] for a in new) == 17
            assert not legal(new, EXIT)
        print("Floor collision at", g, u[:3], v[:3], "with final mask 493")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    order()
    projections()
    shared()
    stars()
