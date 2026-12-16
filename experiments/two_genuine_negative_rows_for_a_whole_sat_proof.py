"""Check actual signed coordinates, a shared solver and the two nearby NOs.

Graph edge permissions activate proper clauses on chosen ordinary variables.
Every other clause has at least two reserve names, except a possible
additional requirement per selected coordinate. Unlisted permissions are one.
"""

from itertools import combinations, product
from math import comb

import z3
from check_binary_rank_selectors_on_both_affine_sat_restrictions import (
    decode_corner,
    permission_index,
)
from sharing_boolean_elimination_under_the_affine_permission_guard import (
    cancellation,
    check_layout,
    compile_packet_solver,
    literal_oracle,
)


def reduce_pair(edge, other):
    """Make edge into one switch. Satisfy a distinct compulsory clause for free."""
    assert set(edge) != set(other)
    a = next(x for x in other if x not in edge)
    pivot = next(x for x in edge if abs(x) != abs(a))
    pins = {abs(a): a > 0}
    for lit in edge:
        if lit != pivot:
            key = abs(lit)
            assert pins.setdefault(key, lit < 0) == (lit < 0)
    return pivot, pins


def check_pairs():
    count = 0
    for i in range(8):
        edge = decode_corner(6, i)
        for j in range(8 * comb(6, 3)):
            if i == j:
                continue
            other = decode_corner(6, j)
            pivot, pins = reduce_pair(edge, other)
            seen = set()
            for bits in product((False, True), repeat=6):
                if not all(bits[k - 1] == v for k, v in pins.items()):
                    continue

                def value(lit, bits=bits):
                    return bits[abs(lit) - 1] == (lit > 0)

                assert any(map(value, other))
                assert value(pivot) == any(map(value, edge))
                seen.add(value(pivot))
            assert len(seen) == 2
            count += 1
    assert count == 1272
    print("all signed pairs up to relabelling", count)


def public(n, row):
    i = permission_index(n, row)
    assert tuple(sorted(row, key=abs)) == tuple(decode_corner(n, i))
    return i


class Permissions:
    def __init__(self, n):
        self.n = n
        self.form = [None] + [z3.Bool("x" + str(i)) for i in range(1, n + 1)]

    def install(self, zeros):
        # Read back the actual corners, without the graph.
        tests = []
        for j in sorted(zeros):
            assert 0 <= j < 8 * comb(self.n, 3)
            row = decode_corner(self.n, j)
            tests.append(
                z3.Or([self.form[z] if z > 0 else z3.Not(self.form[-z]) for z in row])
            )
        return tests

    def check(self, zeros, expected):
        solver = z3.Solver()
        solver.add(self.install(zeros))
        status = solver.check()
        assert status == (z3.sat if expected else z3.unsat)
        if expected:
            model = solver.model()
            val = [False] + [
                z3.is_true(model.eval(v, model_completion=True)) for v in self.form[1:]
            ]
            assert all(
                any(val[abs(lit)] == (lit > 0) for lit in decode_corner(self.n, j))
                for j in zeros
            )


def graph():
    # Six private variables per possible edge. The other clause may share
    # the very same three names and differ in just one sign.
    base = 6 * 21
    n = base + 3 + 9 * 7
    P = Permissions(n)
    pads = tuple(range(base + 1, base + 4))
    free = public(n, pads)
    fixed = set(range(free - 7, free))
    colors = []
    for i in range(7):
        a, b, c, d, e, f, t, u, w = range(base + 4 + 9 * i, base + 13 + 9 * i)
        colors.append((a, b, c, d, e, f))
        fixed.update(
            public(n, row) for row in ((a, b, t), (-t, c, u), (-u, d, w), (-w, e, f))
        )
    E = []
    for j, (left, right) in enumerate(combinations(range(7), 2)):

        def pack(row, j=j):
            return tuple(x + (6 * j if x > 0 else -6 * j) for x in row)

        edge = pack(decode_corner(6, j % 8))
        other = pack(decode_corner(6, (j % 8) ^ 1 if j % 2 else 8 + (j * 37) % 152))
        pivot, pins = reduce_pair(edge, other)
        fixed.add(public(n, other))
        for k, v in pins.items():
            fixed.add(public(n, (k if v else -k, *pads[:2])))
        for a, b in zip(colors[left], colors[right], strict=True):
            fixed.add(public(n, (-pivot, -a, -b)))
        E.append(public(n, edge))
    assert len(set(E)) == 21 and not (fixed & set(E)) and free not in fixed
    P.check(fixed, True)
    P.check(fixed | {free}, False)
    P.check(fixed | set(E), False)
    for e in E:
        P.check(fixed | (set(E) - {e}), True)
    # Downward closure of satisfiable requirement sets covers every proper
    # subgraph using the 21 explicit models from the deletion tests.
    print(
        "K7, n, fixed, checked graphs, independent singleton",
        8 * comb(n, 3),
        len(fixed),
        1 << 21,
        free,
    )


def top_proof(d, table, g, xbit):
    stack = [g]
    chosen = set()
    while stack:
        u = stack.pop()
        if u in chosen:
            continue
        assert table[u] & xbit
        chosen.add(u)
        if u >= d.offset:
            a, b = d.args(u)
            if u % 2 == 0:
                stack.extend((a, b))
            else:
                stack.append(a if table[a] & xbit else b)
    return chosen


def affine():
    names, layout, width, inputs, _ = check_layout()
    U = (1 << 1040) - 1
    # The first NO has exactly the same 1496 retained bits and forces every
    # clause on an untouched triple. The second removes one layout permission.
    untouched = next(
        i
        for i in range(comb(names, 3))
        if all(8 * i + j not in layout for j in range(8))
    )
    killed = {untouched * 8 + j for j in range(8)}
    x, z = 1024 + 15, 1024 + 13
    assert (literal_oracle(names, layout, inputs) >> 13) & 7 == 6

    def forced(col):
        return {p for p, w in zip(layout, inputs, strict=True) if not (w >> col & 1)}

    fx, fz = forced(x), forced(z)
    assert fx < fz and len(fz - fx) == 1
    D = Permissions(names)
    D.check(fx, True)
    D.check(fx | killed, False)
    D.check(fz, False)
    # H is the original verified solver. I enforces complete packets and
    # all nonlayout bits P. On I, G=not I is false. For the total cover
    # (H and (P or not P)) or G, every proof on x requires H and P. No
    # NO can carry both, since H verifies its word on all retained clauses.
    # P has a chain of ANDs. Its entire proof at x persists at z.
    for restore in (True, False):
        d, _, [(H, _)] = compile_packet_solver(names, layout, [0], restore=restore)
        table = d.evaluate(inputs, U)
        assert cancellation(d, table, H)[:4] == (6207, 312, 99, 38)
        cert = top_proof(d, table, H, 1 << x)
        assert not (table[H] >> z & 1)
        # Columns x, y, z in that order, where y is the first NO. Every H
        # name on this proof is true at y by agreement on the entire layout.
        t = {g: ((table[g] >> x & 1) * 3) | ((table[g] >> z & 1) * 4) for g in cert}
        assert all(mask & 2 for mask in t.values())
        p = 0b101
        equal_packet = 0b011
        I = p & equal_packet
        G = 7 ^ I
        taut = p | (7 ^ p)
        hit = t[H] & taut
        assert I == 1 and hit == 3 and (hit | G) == 7
        assert all(mask & 1 and mask & 6 for mask in (p, taut, hit, hit | G))
        assert not (p & t[H] & 6)
        # Semantic twin where the accepting branch itself has no NO.
        guarded = t[H] & I
        assert guarded == 1 and (guarded | G) == 7
        h = d.stats(H)
        print(
            "affine",
            restore,
            width,
            h["binary"],
            h["shared"],
            "proof",
            len(cert),
            "P chain gates",
            width - len(layout) - 1,
        )


if __name__ == "__main__":
    check_pairs()
    graph()
    affine()
