"""Cubic totals on a fixed tree with a different record at each cut.

Marginal tables are always unfiltered. The selected information is on the
retained law. Counts, headers and label reconstruction are exact.
"""
from collections import Counter, defaultdict
from functools import reduce
from itertools import product
from math import fsum
from operator import xor

from charging_information_on_a_tree_of_measured_cubic_totals import (
    Layout, balls, cubic, decode, edge, linear, moment, record_price, shared, tree,
)
from measuring_information_between_cubic_partial_totals_before_selection import entropy


def instance(b, k):
    n = 2*b
    arms = [tree(list(range(i*n, (i+1)*n))) for i in range(k)]
    t = Layout(n*k+(k == 2), (*arms, n*k) if k == 2 else tree(arms))
    cols = [1 << x for x in range(n)]*k + ([0] if k == 2 else [])
    masks = [((1 << n)-1) << (n*i) for i in range(k)]
    owner = {}
    for e in t.edges:
        ids = [i for i, mask in enumerate(masks)
               if any(not t.leaf_mask[d] & ~mask for d in (e, e[::-1]))]
        assert len(ids) <= 1
        owner[e] = ids[0] if ids else None
    assert sum(x is None for x in owner.values()) == (1 if k == 2 else k-3)
    return t, cols, owner


def info(hist):
    return entropy(hist.values())


def mutual(hist):
    x, y = Counter(), Counter()
    for (u, v), f in hist.items():
        x[u] += f
        y[v] += f
    return info(x)+info(y)-info(hist)


def exposure(h):
    # Keys ((selector, tuple), label). Both nested entropies are conditional on retention.
    y_given_sel = Counter()
    for ((sel, _), y), count in h.items():
        y_given_sel[sel, y] += count
    return mutual(y_given_sel), mutual(h)-mutual(y_given_sel)


def tapes(b, k, den):
    n = 2*b
    for y, count, ok in shared(b, den):
        for xs in product(range(1 << n), repeat=k-1):
            shares = xs+(reduce(xor, xs, y),)
            z = sum(x << (n*i) for i, x in enumerate(shares))
            yield z, y, shares, count, ok


def measure(b, k, den, masked):
    t, cols, who = instance(b, k)
    graph = cubic(b)

    def key(e, shares):
        return shares[who[e]] if masked and who[e] is not None else 0

    counts = defaultdict(lambda: defaultdict(Counter))
    privacy = [Counter() for _ in range(k)]
    for z, y, shares, count, ok in tapes(b, k, den):
        assert linear(cols, z) == y
        if ok:
            for i in range(k):
                privacy[i][shares[:i]+shares[i+1:], y] += count
        for e in t.edges:
            x = linear(cols, z & t.leaf_mask[e])
            counts[e][key(e, shares)][x, x ^ y] += count
    for hist in privacy:
        assert len(hist) == 1 << (b*(2*k-1)) and set(hist.values()) == {1}
    tables = {e: {a: record_price(h) for a, h in dic.items()} for e, dic in counts.items()}
    total = den << (b*(2*k-1))
    assert all(sum(row[0] for row in rows.values()) == total for rows in tables.values())
    cost = fsum(r[6] for rows in tables.values() for r in rows.values())/total
    measured = Counter()
    visits = Counter()
    for z, y, shares, count, ok in tapes(b, k, den):
        if not ok:
            continue
        rows, w, s = {}, {}, {}
        for e in t.edges:
            row = rows[e] = tables[e][key(e, shares)]
            x = linear(cols, z & t.leaf_mask[e])
            w[e] = row[5][x, x ^ y]
            s[e], s[e[::-1]] = row[3][x], row[4][x ^ y]
        loss = 2 if den == 1 else 4  # finite diagnostic, checked on every retained cell
        assert all(moment(s[e], s[e[::-1]], t.m) <= w[e]+loss for e in t.edges)
        ans = balls(t, w, s, 1, loss, 1)
        if ans is None:
            e = next(e for e in t.edges if w[e] < 1 and min(s[e], s[e[::-1]]) > w[e]+loss)
            sel = ("both", (e,))
            live = rows[e]
            assert max(s[e], s[e[::-1]]) < 2*(1+loss)
            assert y in {u ^ v for u, a in live[3].items() for v, d in live[4].items()
                         if max(a, d) < 2*(1+loss)}
        else:
            sel = ("ball", tuple(sorted(ans[2])))
            # The decoder is allowed only the tables at the named edges.
            chosen = {edge(*d): rows[edge(*d)] for d in sel[1]}
            decode(t, cols, graph, chosen, w, loss, 1, z, ans)
        rec = tuple(key(edge(*d), shares) for d in sel[1])
        if masked:
            assert reduce(xor, rec) == y
        measured[(sel, rec), y] += count
        visits[sel] += count
    index, disclosure = exposure(measured)
    assert sum(visits.values())*den == total
    if masked:
        assert len(visits) == 1 and abs(index) < 1e-9 and abs(disclosure-b) < 1e-9
        assert abs(cost) < 1e-9
    else:
        assert abs(disclosure) < 1e-9
        if k == 2 and den == 1:
            assert abs(cost-38) < 1e-9
    print("b,k,1/p,shares", b, k, den, masked, "edges", len(t.edges), "I", round(cost, 8),
          "kept", total//den, "selector/count", len(visits), len(next(iter(visits))[1]),
          "index,conditional", round(index, 8), round(disclosure, 8))


def projected(b, k):
    """Count a proper block XOR vs label, without enumerating all k shares."""
    assert k >= 3 and b >= 3
    t, _, who = instance(b, k)
    graph = cubic(b)
    pairs = Counter((x, x ^ y) for y in graph for x in range(1 << (2*b)))
    q = record_price(pairs)
    assert set(q[5].values()) == {b-2} and abs(q[6]/q[0]-b) < 1e-9
    w, s = {}, {}
    for e, arm in who.items():
        if arm is None:
            w[e] = b-2
            s[e] = s[e[::-1]] = 2*b
        else:
            mask = ((1 << (2*b))-1) << (2*b*arm)
            d = next(d for d in (e, e[::-1]) if not t.leaf_mask[d] & ~mask)
            w[e] = s[d] = 0
            s[d[::-1]] = b
    ans = balls(t, w, s, 1, 2, 1)
    assert ans[4] == k-3 and sorted(who[edge(*d)] for d in ans[2]) == list(range(k))
    assert all(t.leaf_mask[d].bit_count() == 2*b for d in ans[2]) and not ans[3]
    print("projected b,k", b, k, "edges", len(t.edges), "cost", (k-3)*b,
          "selected", len(ans[2]))


def selected_pad():
    # Both positions store exactly the same independent random bit.
    all_records, use = Counter(), Counter()
    for y in cubic(3):
        for pad in range(2):
            all_records[(pad, pad), y] += 1
            use[((y & 1) ^ pad, pad), y] += 1
    assert (mutual(all_records), exposure(use)) == (0, (0, 1))
    print("all pads", mutual(all_records), "index,selected given index", exposure(use))


if __name__ == "__main__":
    for b, k, den in ((3, 2, 1), (3, 2, 3), (2, 3, 1)):
        for masked in (False, True):
            measure(b, k, den, masked)
    for k in (3, 4, 13, 64):
        projected(4, k)
    selected_pad()
