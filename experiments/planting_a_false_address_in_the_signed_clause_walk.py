"""Compressed signed clause checks on proposed power addresses.

Use --print for the full signed reduced instance. All local restriction,
walk and difference-sign checks are deterministic. The large-support
barrier for the actual asymptotic family is proved separately.
"""
from collections import Counter
from itertools import combinations, product
from random import Random
from sys import argv
from unittest.mock import patch

import checking_the_old_clauses_under_every_proposed_power_address as old

# Affine forms use bit zero for the constant. The remaining positions
# are logical edge variables followed by independent private coins.
PAIRS = list(combinations(range(3), 2))


def bit(x):
    return x.bit_count() & 1


def sign(x):
    return 1 - 2 * bit(x)


def split(six, wires):
    a, aa, b, bb, c, cc = six
    i, j, k = wires
    return [(a, aa, i), (-i, b, j), (-j, bb, k), (-k, c, cc)]


def acts(base, private, mode):
    # mode 0..2 toggles a private slot. 3..8 fixes a slot.
    if mode < 3:
        alt, index = private, mode
    else:
        index, alt = divmod(mode-3, 2)
    return [alt if j == index else base for j in range(3)], index


def path(truth, forced, private, choice):
    # A forced hit in each end pair admits an arbitrary threshold.
    if forced:
        return [0]*choice + [private] + [1]*(2-choice)
    a, b, c, use_first = truth
    return [a ^ 1, c if use_first else a ^ 1, c]


def local():
    # Enumerate all 6-literal inputs and allowed restrictions. The logical
    # signs are absorbed into the three truth bits and the fixed slots.
    exact = 0
    seen = [False]*3
    for vals in product(range(2), repeat=3):
        for modes in product(range(9), repeat=3):
            blocks, idx = zip(*(acts(a, 2 << j, r) for j, (a, r) in enumerate(zip(vals, modes))))
            for selected in product(PAIRS, repeat=3):
                six = [blocks[j][r] for j, pair in enumerate(selected) for r in pair]
                forced = six[0] == 1 and six[4] == 1
                # A constant truth bit can equal one accidentally. In the
                # proof only designated hits count, so test that stricter rule.
                forced &= idx[0] == selected[0][0] and idx[2] == selected[2][0]
                forced &= modes[0] >= 3 and modes[2] >= 3
                truth = (*vals, idx[1] != selected[1][0])
                for j in range(3 if forced else 1):
                    wire = path(truth, forced, 16, j)
                    if forced:
                        assert wire[j] == 16
                        seen[j] = True
                    clauses = split_values(six, wire)
                    # A tautological clause has a true constant or a pair
                    # of complementary forms. No other collisions needed.
                    residual = [c for c in clauses if 1 not in c and
                                not any((a ^ 1) in c for a in c)]
                    if any(vals):
                        assert not residual
                    else:
                        assert len(residual) <= 1
                    exact += 1
    assert all(seen)
    print("local split restrictions", exact, "private slots", sum(seen))


def split_values(lits, wire):
    a, aa, b, bb, c, cc = lits
    i, j, k = wire
    return [(a, aa, i), (i ^ 1, b, j), (j ^ 1, bb, k), (k ^ 1, c, cc)]


def sign_form(forms, literal):
    return forms[abs(literal)] ^ int(literal < 0)


def gadget(base, triples, masks, modes, seed):
    """Compile one full majority lift, no selector yet.

    base[j] is the logical affine form on the simple graph at position j.
    The slot variants use fresh bits after the logical mask.
    """
    rng = Random(seed)
    forms, special, target = [0], {}, []
    coin = masks.bit_length()
    for j, value in enumerate(base, 1):
        block, index = acts(value, 1 << coin, modes[j-1])
        coin += 1
        forms.extend(block)
        special[j] = index
    for triple in triples:
        for sel in product(PAIRS, repeat=3):
            six = tuple((1 if a > 0 else -1)*(3*(abs(a)-1)+j+1)
                        for pair, a in zip(sel, triple) for j in pair)
            forced = all(modes[abs(triple[h])-1] >= 3 and
                         special[abs(triple[h])] == sel[h][0] and
                         sign_form(forms, six[2*h]) == 1 for h in (0, 2))
            truth = [sign_form([0]+base, t) for t in triple]
            first = special[abs(triple[1])] != sel[1][0]
            wire = path((*truth, first), forced, 1 << coin, rng.randrange(3))
            coin += 1
            i = len(forms)
            forms.extend(wire)
            target.extend(split(six, (i, i+1, i+2)))
    return forms, target


def signed_moments(seed):
    # Use the Petersen graph. The subdivided edge has one complemented
    # half. After setting the fresh pinned bit, one vertex has odd charge.
    edges = [(j, (j+1)%5) for j in range(5)]
    edges += [(j+5, 5+(j+2)%5) for j in range(5)]
    edges += [(j, j+5) for j in range(5)]
    n = len(edges)
    stars = [sum(2 << j for j, e in enumerate(edges) if i in e) for i in range(10)]
    assert all(t.bit_count() == 3 for t in stars)
    masks = (2 << n)-1
    charge = 2
    cuts = {}
    for subset in range(1 << 10):
        value = 0
        for j, star in enumerate(stars):
            if subset >> j & 1:
                value ^= star
        if subset:
            assert value or subset == 1023
        if 0 < subset.bit_count() < 10:
            assert value.bit_count() >= 3
        if subset.bit_count() <= 4:
            assert value not in cuts
            cuts[value] = sign(subset & charge)
    # Every incident subset folds to the empty set or a singleton by
    # using at most one star. Check the common difference rule as well.
    fold = {}
    for i, star in enumerate(stars):
        term = star
        while True:
            small = star ^ term if term.bit_count() >= 2 else term
            folded = small, cuts[term ^ small]
            assert fold.setdefault(term, folded) == folded
            if not term:
                break
            term = (term-1) & star
    for a, (s, u) in fold.items():
        for b, (t, v) in fold.items():
            assert cuts.get(a ^ b, 0) == (u*v if s == t else 0)
    # Use logical variables 1..15, then the complemented half, then pin.
    base = [2 << i for i in range(n)] + [3, 1]
    nodes = [[i+1 for i, e in enumerate(edges) if j in e] for j in range(10)]
    nodes[1][nodes[1].index(1)] = 16
    nodes.append([1,16,17])
    triples = [tuple(t*v for t, v in zip(s, row)) for row in nodes
               for s in product((1,-1), repeat=3) if s[0]*s[1]*s[2] < 0]
    rng = Random(seed)
    modes = [rng.randrange(3) for _ in base]
    modes[0] = modes[10] = 4   # allow a private threshold at vertex zero
    forms, raw = gadget(base, triples, masks, modes, seed)
    raw.extend((49+i, 49+j) for i, j in PAIRS)
    anchors = [0]

    def apply(u):
        a = 0
        while u:
            v = u & -u
            a ^= forms[v.bit_length()]
            u ^= v
        return a

    for _ in range(256):
        trial = rng.getrandbits(len(forms)-1)
        if all((apply(trial ^ v) & ~masks).bit_count() > 6 for v in anchors):
            anchors.append(trial)
        if len(anchors) == 4:
            break
    assert len(anchors) == 4
    anchor_forms = list(map(apply, anchors))
    shift = [v & ~masks for v in anchor_forms]
    assert min((u ^ v).bit_count() for u, v in combinations(shift, 2)) > 6
    vectors = {}
    tested = 0
    for clause in raw:
        for start, form in zip(anchors, anchor_forms):
            row = Counter()
            for choice in range(1 << len(clause)):
                r = start
                k = 1
                for j, t in enumerate(clause):
                    if (choice >> j) & 1:
                        r ^= 1 << (abs(t)-1)
                        k *= 1 if t > 0 else -1
                # Cancel the common translated anchor, but keep its coin
                # label. Orthogonal labels give a concrete Gram witness.
                local = apply(r ^ start)
                remainder, factor = fold[local & masks & ~1]
                label = ((local ^ form) & ~masks, remainder)
                s = factor * (1-2*(local & 1))
                assert vectors.setdefault(r, (label, s)) == (label, s)
                row[label] += s*k
            assert all(w == 0 for w in row.values())
            tested += 1
    assert vectors[0] == ((0,0), 1)
    print("odd graph", seed, "affine columns", len(forms)-1,
          "cubes", tested, "masks", len(vectors),
          "orthogonal labels", len({v for v, _ in vectors.values()}))

def encoding(seed, paired):
    assert not paired
    # Tiny literal control. Force all three logical bits, contradicting
    # their negative clause. Free just the first pair when the branch is off.
    raw = [(3*p+i+1,3*p+j+1) for p in range(3) for i,j in PAIRS]
    baseline = [0,0,0,1,1,1,1,1,1,1]  # index zero unused
    for sel in product(PAIRS, repeat=3):
        six = tuple(-(3*p+j+1) for p, pair in enumerate(sel) for j in pair)
        index = len(baseline)
        baseline.extend([0,0,0])  # the first pair has a true negative literal
        raw.extend(split(six,(index,index+1,index+2)))
    assert len(baseline) == 91
    check = lambda clause: any(baseline[abs(x)] != (x<0) for x in clause)
    assert [c for c in raw if not check(c)] == [(1,2)]
    # Verify the logical contradiction independently of the path construction.
    for v in range(512):
        if all(any(v>>(j-1)&1 for j in c) for c in raw[:9]):
            assert any(all(v>>(3*p+j)&1 for p,pair in enumerate(sel) for j in pair)
                       for sel in product(PAIRS, repeat=3))
    switch = len(baseline)
    fill = list(range(switch+1,switch+33))
    n = fill[-1]
    # Pad the other pairs on the switch itself. At switch one the
    # surviving clause then projects literally to the intended pair.
    rows = [t for c in raw for t in (
        [c] if len(c) == 3 else [(*c, -switch)] if c == (1,2)
        else [(*c, -switch), (*c, switch)])]
    rows.extend((switch, i if v else -i) for i,v in enumerate(baseline) if i)
    rows.extend((switch, -i) for i in fill)
    rows = [c for row in rows for c in old.early.ternary(row,n)]
    rng = Random(seed)
    cols = [rng.getrandbits(25) for _ in range(n+1)]
    solve, r = old.combine([cols[j] for j in fill])
    assert r == 25
    masks = [0]*(n+1)
    vals = [0]*(n+1)
    for i in range(1,switch):
        vals[i] = baseline[i]*3
        masks[i] = 1 << (i-1)
        for j in old.early.ones(solve(cols[i])):
            masks[fill[j]] ^= masks[i]
    vals[switch] = old.SYN
    for z in range(32):
        goal = sum(((z >> j) & 1) << (5*j) for j in range(5))
        for j in old.early.ones(solve(goal ^ cols[0] ^ cols[switch])):
            vals[fill[j]] |= old.PAIRS[z]
    return raw, cols, vals, masks, rows


def printed(seed):
    # The pilot checks every ternary projection for all 32 proposed
    # pairs and the two true words, on the same signed incidence lists.
    with patch.object(old, "PAD", 4096), patch.object(old, "encoding", encoding):
        old.signed(seed,False)


if __name__ == "__main__":
    local()
    signed_moments(183)
    if "--print" in argv:
        printed(1879)
