"""Charge the union of actual proof fragments, one choice per gate and row."""

from collections import Counter
from itertools import combinations, product
from math import comb

import z3
from check_binary_rank_selectors_on_both_affine_sat_restrictions import decode_corner
from cutting_a_false_acceptance_without_copying_the_shared_circuit import (
    Gates,
    Graph,
    check_layout,
    compile_packet_solver,
    implies,
    leaf,
    literal_oracle,
    pattern,
)
from paying_for_both_affine_operands_of_one_sat_test import instance
from two_genuine_negative_rows_for_a_whole_sat_proof import (
    Permissions,
    public,
    reduce_pair,
)


def residual(g, data):
    # Count gate inputs with multiplicity; fanout need not be one.
    pure = set(g.src) & data
    p = sum(g.fan[a] for a in pure)
    c = 0
    for gate, (x, y) in g.rows.items():
        if x in pure and y in pure:
            pure.add(gate)
        elif x not in pure and y not in pure:
            c += 1
    if g.out not in pure:
        assert p + c <= len(g.rows)
    return p, c


def fragments(g, table, yes, no, swap):
    """Paired samples are a promise. Recheck the whole result on this promise."""
    assert not yes & no and yes and no and not (yes & ~table[g.out])

    def paths(starts):
        steps = Counter(starts)
        wires = {}
        for loc, (a, b) in reversed(g.rows.items()):
            visits = steps[loc]
            if not visits:
                continue
            assert not visits & ~table[loc]
            if loc & 1:
                first = visits & table[b if swap else a]
                u, v = (visits ^ first, first) if swap else (first, visits ^ first)
            else:
                u = v = visits
            assert not u & ~table[a] and not v & ~table[b]
            if u:
                steps[a] |= u
            if v:
                steps[b] |= v
            wires[loc] = bool(u), bool(v)
        return steps, wires

    def full(wires):
        return sum(a and b for a, b in wires.values())

    steps, whole = paths({g.out: yes})
    todo = yes
    ends = {}
    for a in g.labels:
        if not table[a] & no and steps[a]:
            add = steps[a] & todo
            todo &= ~add
            if add:
                assert a in g.rows and not a & 1
                assert all(table[w] & no for w in g.rows[a])
                ends[a] = add
    if todo:
        assert todo == yes
        return None
    sub, used = paths(ends)
    assert set(used) <= set(whole)
    assert all(sub[a] == m for a, m in ends.items())
    assert all(not sub[a] & ~steps[a] for a in sub)
    assert all(a in ends or table[a] & no for a in sub)
    assert not any(
        a in ends and active
        for k in used
        for a, active in zip(g.rows[k], used[k], strict=True)
    )
    # Bypass ORs missing an input, leave every reached binary node in place.
    changes = {}
    for k, (a, b) in used.items():
        if not (a and b):
            assert k & 1
            changes[k] = g.rows[k][0 if a else 1]
    cut = g.rewire(changes, ends)
    joined = full(used) + len(ends) - 1
    assert len(cut.rows) == joined <= full(whole)
    sources = sum(a in steps and a not in sub for a in g.src)
    assert joined + sources <= full(whole)
    result = cut.eval(table)[cut.out]
    assert result & (yes | no) == yes
    return (
        len(g.rows),
        len(whole),
        full(whole),
        len(used),
        full(used),
        len(ends),
        joined,
        sources,
        format(result >> (yes | no).bit_length(), "04x"),
    )


def packet():
    names, layout, _, inputs, tags = check_layout()
    assert literal_oracle(names, layout, inputs) == 0xCCCC
    yes = pattern(leaf(j) for j in range(1024))
    no = ((1 << 1024) - 1) ^ yes
    assert (yes.bit_count(), no.bit_count()) == (362, 662)
    for restore in (False, True):
        d, _, [(root, _)] = compile_packet_solver(names, layout, [0], restore=restore)
        b = d.xor(d.var(tags[0]), d.var(tags[1]))
        wrap = d.meet(d.join(root, b), d.join(root, b ^ 1))
        bad = d.join(wrap, root ^ 1)
        vals = d.evaluate(inputs, (1 << 1040) - 1)
        for label, out in [("exact", root), ("all", bad)]:
            g = Graph(d, out)
            assert (vals[out] & no) == (0 if label == "exact" else no)
            assert g.eval(vals)[out] == vals[out]
            for flip in (False, True):
                summary = fragments(g, vals, yes, no, flip)
                assert summary is not None
                print("packet", restore, label, flip, summary)


def dual_net(diagram):
    # Diagram inputs are deletions. The reference for a positive deletion
    # is a negative permission. Instantiate both rails without reductions.
    d = Gates(diagram.n)
    refs = [None] + [d.var(i) ^ 1 for i in range(diagram.n)]
    rows = {}

    def name(i):
        return refs[abs(i)] ^ int(i < 0)

    for op, a, b in diagram.gates:
        slot = (len(refs) << 1) | int(op == "|")
        rows[slot] = name(a), name(b)
        rows[slot ^ 1] = name(a) ^ 1, name(b) ^ 1
        refs.append(slot)
    return Graph(d, refs[-1], cleanup=[], extra=rows)


def supported(v):
    diagram, _, special = instance(v)
    n = diagram.n
    g = dual_net(diagram)
    rows = []
    for j in range(8):
        live = {i for i in range(n) if i % 8 == j}
        rows.append(live)
        for lock, b in special:
            z = live | lock
            if len(z) % 2 != len(live) % 2:
                z ^= {b}
            assert lock <= z and len(lock) == 8
            rows.append(z)
    for j, z in enumerate(rows):
        # For the negative rows, the lock alone consists of all eight
        # forbidden corners. For the positive ones use a direct word.
        if j % 3:
            lock, _ = special[(j % 3) - 1]
            assert lock <= z and len({i // 8 for i in lock}) == 1
        else:
            truth = j // 3 == 7
            assert all(
                any((lit > 0) == truth for lit in decode_corner(v, i)) for i in z
            )
    mask = (1 << len(rows)) - 1
    src = [0, mask]
    for i in range(n):
        deletion = pattern(i in z for z in rows)
        src.extend([mask ^ deletion, deletion])
    table = g.eval(src)
    assert table[g.out] == diagram.eval(rows)[-1] == mask
    data = {
        name
        for i in range(n)
        if max(map(abs, decode_corner(v, i))) <= v - 6
        for name in (g.d.var(i), g.d.var(i) ^ 1)
    }
    for j in range(0, len(rows), 3):
        # Test all reachable names, even those not in the chosen proof.
        assert all(
            ((x >> j) & 1) in {((x >> (j + 1)) & 1), ((x >> (j + 2)) & 1)}
            for x in table.values()
        )
        for flip in (False, True):
            assert fragments(g, table, 1 << j, 6 << j, flip) is None
    print("supported", v, n, len(g.rows), residual(g, data))


def four():
    # Direct specification, one corner per triple.
    v = 4
    n = 8 * comb(v, 3)
    d = Gates(n)
    permissions = [z3.Bool(f"p{j}") for j in range(n)]
    src = [z3.BoolVal(False), z3.BoolVal(True)]
    for p in permissions:
        src.extend([p, z3.Not(p)])
    words = []
    for bits in product((False, True), repeat=v):
        words.append(
            [
                j
                for j in range(n)
                if not any(bits[abs(x) - 1] == (x > 0) for x in decode_corner(v, j))
            ]
        )
    assert all(len(w) == 4 for w in words)
    truth = z3.Or([z3.And([permissions[j] for j in w]) for w in words])

    def plug(f, i, j, x, y):
        return z3.substitute(
            f, (permissions[i], z3.BoolVal(x)), (permissions[j], z3.BoolVal(y))
        )

    amount = 0
    for i, j in combinations(range(8), 2):
        a, b = (
            d.any(d.all(d.var(k) for k in w[1:]) for w in words if w[0] == l)
            for l in (i, j)
        )
        r = d.any(d.all(d.var(k) for k in w) for w in words if w[0] not in (i, j))
        w = d.join(a, b)
        pi, pj = d.meet(d.var(i), a), d.meet(d.var(j), b)
        k = d.join(d.join(pi, pj), w ^ 1)
        # Both positives only through k. A negative path avoids k.
        answer = d.join(r, d.meet(k, d.join(w, d.meet(d.var(j) ^ 1, r))))
        g = Graph(d, answer)
        table = g.eval(src)
        assert implies(z3.BoolVal(True), table[answer] == truth)
        region = z3.And(
            z3.Not(plug(truth, i, j, False, False)), plug(truth, i, j, True, True)
        )
        assert implies(region, table[k] == truth)
        assert not implies(truth, table[k]) and not implies(table[k], truth)
        # The same annotated pair can be shared asymmetrically. Insert
        # another use of pj and check both forced choices on the original bits.
        shared = d.join(d.join(pi, pj), d.join(r, d.meet(pj, d.var(8))))
        u = Graph(d, shared)
        s = u.eval(src)
        assert u.fan[pj] > 1 and u.fan[pi] == 1
        assert implies(z3.BoolVal(True), s[shared] == truth)
        top = z3.And(permissions[i], permissions[j], truth)
        for q, want in [(i, False), (j, True)]:
            forced = z3.And(
                top, z3.Not(z3.substitute(truth, (permissions[q], z3.BoolVal(False))))
            )
            assert not implies(z3.BoolVal(True), z3.Not(forced))
            assert implies(forced, s[pj] == want)
        amount += 1
    print("all catalogue squares", v, n, amount)


def graph():
    # Each of the 21 edges gets a switch and a second imposed clause.
    # k is independent of both branches. The first two permissions in
    # the test can overlap on all three names or be on disjoint triples.
    start = 21 * 6
    mode = start + 10
    pads = mode + 1, mode + 2, mode + 3
    base = pads[-1]
    v = base + 7 * 10
    P = Permissions(v)
    F = {
        public(v, tuple(a * b for a, b in zip(s, pads, strict=True)))
        for s in product([-1, 1], repeat=3)
        if s != (1, 1, 1)
    }
    colors = []
    for i in range(7):
        a, b, c, d, e, f, t, u, w, r = range(base + 10 * i + 1, base + 10 * i + 11)
        colors.append((a, b, c, d, e, f))
        F.update(
            public(v, row)
            for row in [(mode, a, t), (-t, b, u), (-u, c, w), (-w, d, r), (-r, e, f)]
        )
    signs = []
    for j, (x, y) in enumerate(combinations(range(7), 2)):

        def shifted(index, j=j):
            return tuple(
                k + 6 * j if k > 0 else k - 6 * j for k in decode_corner(6, index)
            )

        edge = shifted(j % 8)
        other = shifted((j % 8) ^ 1 if j % 2 else 8 + 37 * j % 152)
        pivot, pins = reduce_pair(edge, other)
        F.add(public(v, other))
        for key, on in pins.items():
            F.add(public(v, (key if on else -key, *pads[:2])))
        for l, r in zip(colors[x], colors[y], strict=True):
            F.add(public(v, (-pivot, -l, -r)))
        signs.append(public(v, edge))
    edges = set(signs)
    assert len(edges) == 21 and not F & edges
    f = (start + 1, start + 2, start + 3)
    third = (start + 7, start + 8, start + 9)
    for alt in [(-f[0], *f[1:]), (start + 4, start + 5, start + 6)]:
        a, b, k = (public(v, clause) for clause in (f, alt, third))
        force = set(F)
        # mode false: first alternative, with permission k irrelevant.
        # mode true: second alternative, which also needs permission k.
        for m, g, h in [(mode, f, alt), (-mode, alt, f)]:
            for lit in g:
                force.add(public(v, (m, -lit, pads[0])))
            extra = next(lit for lit in h if lit not in g)
            force.add(public(v, (m, extra, pads[0])))
            for lit in third:
                force.add(public(v, (m, lit if m > 0 else -lit, pads[0])))
        assert not force & (edges | {a, b, k})
        # Both opposite extreme graphs, and every maximal proper one.
        count = 0
        for disabled in [set(), edges, *[edges - {e} for e in edges]]:
            for i, j, t in product([0, 1], repeat=3):
                row = (
                    force
                    | disabled
                    | {p for p, vv in [(a, i), (b, j), (k, t)] if not vv}
                )
                P.check(row, bool((i and disabled != edges) or (j and t)))
                count += 1
        print("two alternatives, third switch", v, len(force), a, b, k, count)


if __name__ == "__main__":
    four()
    graph()
    for size in [12, 18]:
        supported(size)
    packet()
