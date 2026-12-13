"""A 27-label comparison on five blocks with the first still positive.

Other blocks cost four or five. The displayed answers cannot all extend
to a genuine 27-run selector. Other policies may change the first tag
while its own report menu is still nonempty.
"""

from base64 import b85decode
from collections import Counter
from hashlib import sha256
from zlib import decompress
from functools import cache
from itertools import combinations, product
from math import prod

from check_the_price_gap_on_six_free_hall_blocks import (
    COST, WORDS, common, host, lift, reports, set_bits, submasks,
)

FULL = 511
SQUARE = 27
DIAGONAL = (0, 4)
SIDE = (1, 3)
FAVORITE = {0: 54, 1: 46, 4: 45, 3: 53}
LOCAL = tuple(sorted(g for g in WORDS if COST[g] >= 4))
CLOSED = tuple(g for g in LOCAL if SQUARE not in WORDS[g])
PAIRS = tuple((FULL ^ (1 << a), FULL ^ (1 << b)) for a in DIAGONAL for b in SIDE)
OLD = host([3]*5)
FIRST = tuple(sorted(g for g in COST if COST[g] > 0))
REST = tuple(g for g in FIRST if SQUARE not in WORDS[g])
SMALL = tuple(g for g in REST if COST[g] < 4)
# Increasing first mask, votes 0, 1, unresolved. Low six bits are
# the chosen four-set. The high bit means two above the price floor.
DATA = decompress(b85decode(
    b'c-mc1J<9Ab3_OBMRY|L2*=<4$S$v0-TY1|Q#%>lHBy{*E*-1Wlc#tP!{Y*sLMzqmpc%+A3%Wt7&;rE;Q'
    b'#JfY&cIWopK;-Vvo4929Ps_>5RT<@ujZh!-0r-62j2$Yb^thjX%R&Ixbhtdg6sN5Za`7~v$q=ms2<ESz'
    b'8NTpUVt^PYGq$@JT}o$ujL_`?&oevM`_F9lVAxX}h{u6<#MC2QirPcGm!k@@;hCS?y@zb$a()g2IXml+'
    b'&pxlB=T(Z~Fyb_7pR5Vy4Y`ZVuYy<@>$=jqTBLPstOC^9NrmA`Un^SwlsYGD-nZr(Kx@ztTf<g?y=V6J'
    b'*J_zjLJ%>8JBCnYl1~29hhp0n7*%RxJpCz3uAYh`1Qb+bnpC=8Bw)c>P`nrMqRq4fQ3R#T{{Tt$#2)'
))
assert len(DATA) == 3*len(SMALL) == 651
assert sha256(DATA).hexdigest() == 'd5fd0bba463a962b583f4ead390c2570c7d630ed556945eff46ab9ef6a07c97f'
ROW = {(g, t): (16+COST[g]+1+(v >> 6), v & 63)
       for (g, t), v in zip(product(SMALL, (0, 1, None)), DATA, strict=True)}


def holes(g, subset):
    return tuple(i for i in subset if not g >> i & 1)


@cache
def vote(g):
    if not holes(g, SIDE):
        return 0
    if not holes(g, DIAGONAL):
        return 1
    return None


@cache
def last(g, a, b, c):
    """The last coordinate is unused when every square has failed."""
    if COST[g] < 4:
        choice = next((i for i in (0, 1) if (a, b, c).count(i) >= 2), None)
        return ROW[g, choice]
    diag, edge = holes(g, DIAGONAL), holes(g, SIDE)
    if not edge:
        return 22, FAVORITE[diag[0]]
    for k in (0, 1):
        if (a, b, c).count(k) >= 2:
            w = FAVORITE[DIAGONAL[k]]
            if w in WORDS[g]:
                return 22, w
    return 21, FAVORITE[edge[0]]


def selector(masks):
    if len(masks) != 5 or masks[0] not in FIRST or not all(g in LOCAL for g in masks[1:]):
        raise ValueError("requires positive first mask and four further prices at least four")
    for tag, g in enumerate(masks):
        if SQUARE in WORDS[g]:
            return 27-tag, lift(15, 3*tag, 3, SQUARE)
    rank, w = last(masks[0], *map(vote, masks[1:4]))
    return rank, lift(15, 0, 3, w)


def original(gs):
    level, word = selector(gs)
    assert word.bit_count() == 16 and all(
        OLD(gs, i, j) for i, j in combinations(set_bits(word), 2))
    return level, word


def le(g, h):
    return not g & ~h


def comparisons(first):
    closed = tuple(g for g in first if SQUARE not in WORDS[g])
    assert len(LOCAL) == 28 and len(CLOSED) == 16
    assert all(COST[g] == 4 for g in CLOSED)
    for g in LOCAL:
        assert (SQUARE not in WORDS[g]) == bool(holes(g, DIAGONAL+SIDE))
    for i, w in FAVORITE.items():
        assert common(FULL ^ (1 << i)) == {w}
    assert all(len(holes(g, poles)) <= 1 for g in CLOSED for poles in (DIAGONAL, SIDE))
    assert all(any(w in WORDS[g] for w in (54, 45)) for g in CLOSED)
    assert all(vote(a) == 0 and vote(b) == 1 for a, b in PAIRS)

    # Exact multiplicities after collapsing the voting positions.
    count = Counter(map(vote, CLOSED))
    pairs = Counter((vote(g), vote(h)) for g in CLOSED for h in CLOSED if le(h, g))
    assert all(x == y or y is None for x, y in pairs)
    freq = Counter()
    for g in closed:
        assert max(last(g, t, t, t)[0] for t in (0, 1)) == 18+COST[g]
        for votes in product(count, repeat=3):
            level, w = last(g, *votes)
            assert w in WORDS[g] and level-COST[g] in (17, 18)
            freq[level, w] += prod(count[x] for x in votes)*len(CLOSED)
    assert sum(freq.values()) == len(closed)*len(CLOSED)**4

    changes = checked = 0
    for g, h in product(closed, repeat=2):
        if not le(h, g):
            continue
        for path in product(pairs, repeat=3):
            left, right = zip(*path)
            old, u = last(g, *left)
            new, v = last(h, *right)
            assert new + int(u != v) <= old
            times = prod(pairs[x] for x in path)*pairs.total()
            checked += times
            changes += times*(u != v)
    assert checked == sum(le(h, g) for g in closed for h in closed)*pairs.total()**4

    # States are labelled by the index of the first live square.
    # The additional label 5 covers precisely the old comparisons.
    hit = Counter((g in CLOSED, h in CLOSED)
                  for g, h in product(LOCAL, repeat=2) if le(h, g))
    first_hit = Counter((g in closed, h in closed)
                        for g, h in product(first, repeat=2) if le(h, g))

    def first_live(bits):
        return next((i for i, disabled in enumerate(bits) if not disabled), 5)
    total = 0
    for head in first_hit:
        for path in product(hit, repeat=4):
            i, j = map(first_live, zip(head, *path))
            assert i <= j
            if i < j:
                assert 27-i > 27-j
                changes += first_hit[head]*prod(hit[k] for k in path)
            total += first_hit[head]*prod(hit[k] for k in path)
    assert total == first_hit.total()*hit.total()**4
    print("Inputs, comparable pairs, changes", len(first)*len(LOCAL)**4, total, changes)
    print("Closed squares, comparable pairs, by level", sum(freq.values()), checked,
          Counter({l: sum(v for (r, _), v in freq.items() if r == l) for l, _ in freq}))


def overlaps():
    # Every family varying k local pairs with other top masks fixed
    # has the desired projection obstruction at cost p+2. When one
    # square is live the rank inequality is automatic.
    histogram = {i: Counter() for i in (1, 2, 3, 4)}
    locations = range(5)
    top = tuple(sorted({g for pair in PAIRS for g in pair}))
    all_inputs = Counter(original(gs)[0] for gs in product(top, repeat=5))
    assert all_inputs == {22: 1024}
    for triple in combinations(locations, 3):
        other = [i for i in locations if i not in triple]
        for varying in product(PAIRS, repeat=3):
            for fixed in product(*(REST if i == 0 else CLOSED for i in other)):
                domain = dict(zip(triple, varying))
                domain.update((i, (g,)) for i, g in zip(other, fixed))
                p = 4 if 0 in triple else COST[fixed[0]]
                high = sum(last(gs[0], *map(vote, gs[1:4]))[0] == 18+p for gs in
                           product(*(domain[i] for i in locations)))
                assert high >= 2
                histogram[p][high] += 1
    assert histogram[4] == {2: 15360, 4: 12800, 6: 39936, 8: 95744}
    assert sum(row.total() for row in histogram.values()) == 163840+4*64*217*16
    print("High assignment counts by price of first block", histogram)


def leaving():
    # All sixteen choices of the other four binary holes. At empty
    # first mask, at least one of these tails costs >= 18 by the
    # projection bound. No advance choice of which tail is made.
    cases = Counter()
    for tail in product(PAIRS[0], repeat=4):
        b = int(sum(map(vote, tail[:3])) >= 2)
        tag = 493 if b == 0 else 508
        third = 485 if b == 0 else 500
        start = (509,) + tail
        path = [start[:j] + (511,)*(5-j) for j in range(6)]
        path += [(tag,) + tail, (third,) + tail]
        records = [original(gs) for gs in path]
        assert [k for k, _ in records] == list(range(27, 19, -1))
        assert records[5][1] == lift(15, 0, 3, (54, 45)[b])
        assert records[6][1] == lift(15, 0, 3, 46)
        assert COST[tag] == 4 and COST[third] == 3
        for later, (_, old) in zip(path[1:], records[:-1], strict=True):
            assert not all(OLD(later, i, j) for i, j in combinations(set_bits(old), 2))
        cases[tag, third] += 1
    assert cases == {(493, 485): 8, (508, 500): 8}
    print("First loss at equal price, next loss at lower price", cases)

    # Whatever the first-block reply, an edge deletion keeps at least
    # one less unit of price. Bringing all its bits to zero then
    # restores the very same tail, with an arbitrary answer there.
    for g in FIRST:
        assert COST[g] == 1+min(max(COST[g ^ (1 << i)] for i in set_bits(g)
                                   if w not in WORDS[g ^ (1 << i)]) for w in reports(g))
    print("Nonempty local inputs with checked loss", len(FIRST))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions.")
    comparisons(LOCAL)
    comparisons(FIRST)
    leaving()
    overlaps()
