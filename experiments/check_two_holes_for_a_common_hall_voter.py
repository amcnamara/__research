"""Two overlapping eight-setting tests at one adverse majority.

The comparison stops at the complete downward closure at fixed price.
It is not a full five-block selector.
"""

from collections import Counter
from functools import cache
from itertools import product

from check_majority_at_the_last_square_of_five_hall_blocks import (
    COST, FAVORITE, FULL, WORDS, common, le, lift, selector, submasks, vote,
)
from check_returning_to_the_first_live_block_of_five_hall_squares import legal

P, Q = 510, 509


@cache
def lower(m):
    return tuple(h for h in submasks(m) if COST[h] == COST[m])


def below(gs):
    return product(*map(lower, gs))


def box(first, majority, minority):
    a, b = (P, Q) if first == 485 else (Q, P)
    return {(first, h, k, l, d) for h, k, l, d in
            product((majority, minority), (a, b), (a, b), (P, Q))
            if (h == majority) + (k == a) + (l == a) >= 2}


def check(first, i, j, k, flip):
    # A and B are different majority punctures of the same voter.
    a, b, c = (FULL ^ (1 << e) for e in (i, j, k))
    u, v, w = (FAVORITE[e] for e in (i, j, k))
    assert vote(a) == vote(b) == int(first == 500) != vote(c)
    assert COST[a & b] == 3 and COST[a & c] == COST[b & c] == 4
    assert lower(first) == (first,) and COST[first] == 3
    # WORDS also contains five- and six-vertex choices when legal.
    for m, t in zip((a, b, c), (u, v, w), strict=True):
        assert common(m) == {t} and t.bit_count() == 4
        assert any(x.bit_count() > 4 for x in WORDS[m])
    assert u in WORDS[c] and v in WORDS[c] and u != v
    assert all(u in WORDS[g] or v in WORDS[g] for g in lower(c))
    left, right = box(first, a, c), box(first, b, c)
    assert len(left) == len(right) == 8 and len(left & right) == 2

    def answer(gs):
        _, h, _, _, d = gs
        if not le(h, c):
            assert le(h, a) != le(h, b)
            return 20, u if le(h, a) else v
        p, q = (Q, P) if flip else (P, Q)
        if le(d, p) and not le(d, q) and u in WORDS[h]:
            return 20, u
        if le(d, q) and not le(d, p) and v in WORDS[h]:
            return 20, v
        return 19, w

    assert Counter(map(answer, left)) == {(20, u): 7, (20, v): 1}
    assert Counter(map(answer, right)) == {(20, v): 7, (20, u): 1}
    shared = tuple(answer(gs)[1] for gs in sorted(left & right, reverse=True))
    assert shared == ((v, u) if flip else (u, v))

    data = {sub: answer(sub) for gs in left | right for sub in below(gs)}
    before = {485: 493, 500: 508}[first]
    raw = {name: lift(15, 3, 3, name) for name in (u, v, w)}
    assert len(set(raw.values())) == 3
    stats = Counter()
    for gs, (level, name) in data.items():
        assert sum(COST[g] for g in gs) == 19
        assert legal(gs, raw[name])
        prev = (before,) + gs[1:]
        old, old_word = selector(prev)
        assert old >= 21 and old_word != raw[name]
        for sub in below(gs):
            height, child = data[sub]
            assert height+(name != child) <= level
            stats["all"] += 1
            if name != child:
                stats["changed"] += 1
                stats["voluntary"] += name in WORDS[sub[1]]
    assert stats == {"all": 78489, "changed": 8190, "voluntary": 5598}
    assert len(data) == 6525
    assert Counter(data.values()) == {(20, u): 2800, (20, v): 2800, (19, w): 925}
    # Two aligned opposite nonvoter singles cannot both be at
    # the floor with the other masks fixed.
    assert not any(data.get(gs[:-1]+(Q,), (20,))[0] == 19
                   for gs, (level, _) in data.items() if level == 19 and gs[-1] == P)
    print("First, voter holes, shared outputs, floor output, states and pairs",
          first, (i, j, k), shared, w, len(data), stats)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    for first, i, j, k in ((485, 0, 4, 1), (485, 0, 4, 3),
                           (500, 1, 3, 0), (500, 1, 3, 4)):
        for flip in (False, True):
            check(first, i, j, k, flip)
