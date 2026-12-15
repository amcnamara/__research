"""Find a smallest set of active loss sites intersecting every true proof."""

from collections import Counter
from functools import cache
from itertools import combinations

from sharing_boolean_elimination_under_the_affine_permission_guard import (
    aligned,
    check_layout,
    compile_packet_solver,
    leaf,
    pattern,
)


def elimination(d, out, table, exact):
    U = (1 << 1024) - 1
    X = pattern(leaf(j) for j in range(1024))
    assert table[out] & U == X
    Y = U ^ X
    bits = aligned(range(10))

    @cache
    def pay(t):
        if not t:
            return 0
        if not exact:
            return X
        mask = X
        for v in bits:
            if not t & v:
                mask &= ~v
            if not t & ~v:
                mask &= v
        return mask

    live = sorted(d.cone(out))
    losses = {}
    affected = set()
    pairs = []
    for g in live:
        acc = pay(table[g] & Y)
        if g < d.offset:
            assert not table[g] & X & ~acc
            continue
        a, b = d.args(g)
        if g % 2 == 0:
            err = table[g] & pay(table[a] & Y) & pay(table[b] & Y) & ~acc
            if err:
                losses[g] = err
        if g in losses or a in affected or b in affected:
            affected.add(g)
            pairs.append((g, a, b, g % 2))

    def survives(selected):
        # This asks about a chosen AND on a true proof. All OR choices
        # remain available, so the root is one iff some proof avoids it.
        modified = table.copy()
        kills = {g: losses[g] for g in selected}
        for g, a, b, join in pairs:
            if join:
                modified[g] = modified[a] | modified[b]
            else:
                modified[g] = modified[a] & modified[b] & ~kills.get(g, 0)
        return modified[out] & X

    assert survives(()) == X and not survives(losses)
    # Never touch unselected gates unless a changed child might reach them.
    ordinary = None
    for k in range(1, len(losses) + 1):
        all_cuts = certs = 0
        first = None
        for subset in combinations(losses, k):
            covered = 0
            for g in subset:
                covered |= losses[g]
            if covered != X:
                continue
            all_cuts += 1
            if ordinary is None:
                ordinary = k
            if not survives(subset):
                first = first or subset
                certs += 1
        if certs:
            return len(losses), ordinary, k, all_cuts, certs, first
    raise AssertionError("lost the soundness cut")


def model(m):
    # Packed truth columns. A certificate either selects a true row term
    # or takes the entire conjunction of the final m inputs.
    n = 3 * m
    U = (1 << (1 << n)) - 1
    cols = [(U // ((1 << (1 << j)) + 1)) << (1 << j) for j in range(n)]
    assert all(
        v >> ((1 << j) - 1) & 3 == 2 and v.bit_count() == 1 << (n - 1)
        for j, v in enumerate(cols)
    )
    a, b, c = cols[:m], cols[m : 2 * m], cols[2 * m :]
    G = [x & y for x, y in zip(a, b, strict=True)]
    all_c = U
    for y in c:
        all_c &= y
    C = base = all_c
    off = []
    for i, g in enumerate(G):
        C |= g
        base |= g & c[i]
        for j in range(m):
            if i != j:
                base |= g & a[j]
                off.append((i, j))

    indices = range(1 << len(off)) if m <= 4 else (0, 1, (1 << len(off)) - 1, 0x112314)
    seen = set()
    sizes = Counter()
    for index in indices:
        edges = {(j, j) for j in range(m)}
        f = base
        for k, (i, j) in enumerate(off):
            if index >> k & 1:
                edges.add((i, j))
                f |= G[i] & c[j]
        assert f not in seen
        seen.add(f)
        Y = U ^ f
        assert not f & ~C and C ^ f
        # Every assignment on at most two coordinates has a negative extension.
        assert all(x & y & Y for x, y in combinations(cols, 2))
        # No true term can give an exact proof. The row AND itself is
        # already a loss if the proof goes through that row.
        for i, g in enumerate(G):
            assert g & Y
            blocked = 0
            for z in cols:
                if not g & Y & z:
                    blocked |= z
            assert not g & f & ~blocked
        assert not all_c & Y
        # Weak pruning leaves each row term untouched. Recomputing with
        # the empty term cut eliminates precisely the all-c-only positives.
        weak = 0
        for g in G:
            weak |= g
        assert weak & f and C & ~weak and (C & ~weak) == (f & ~weak)
        degree = [sum(a0 == i for a0, _ in edges) for i in range(m)]
        assert (C ^ f).bit_count() == sum(1 << (2 * m - 1 - t) for t in degree)
        sizes[(C ^ f).bit_count()] += 1
    print(
        "rows, graphs, minimum and maximum wrong inputs",
        m,
        len(seen),
        min(sizes),
        max(sizes),
    )


if __name__ == "__main__":
    for m in (3, 4, 6):
        model(m)
    names, layout, _, inputs, tags = check_layout()
    for restore in (True, False):
        d, _, [(decision, _)] = compile_packet_solver(
            names, layout, [0], restore=restore
        )
        bit = d.xor(d.var(tags[0]), d.var(tags[1]))
        top = d.meet(d.join(decision, bit), d.join(decision, bit ^ 1))
        table = d.evaluate(inputs, (1 << 1040) - 1)
        for out in (decision, top):
            for exact in (True, False):
                result = elimination(d, out, table, exact)
                ordinary = (12, 8, 8, 4, 2) if exact else (19, 5, 5, 15, 1)
                expected = (ordinary[0] + 1, 1, 1, 1, 1) if out == top else ordinary
                assert result[:5] == expected
                print(
                    "restore,wrapped,exact",
                    restore,
                    out == top,
                    exact,
                    result,
                )
